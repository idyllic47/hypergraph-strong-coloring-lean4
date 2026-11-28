import HypergraphColoring.FiniteBias

namespace HypergraphColoring

abbrev PairState := Bool × Bool

def pairAt (i j : Fin n) (s : VertexSet n) : PairState := (s i,s j)

def setPair (i j : Fin n) (s : VertexSet n) (p : PairState) : VertexSet n :=
  fun w => if w = i then p.1 else if w = j then p.2 else s w

def sortPair (f : PairState → Bool) : PairState → Bool
  | (true,false) => f (true,false) || f (false,true)
  | (false,true) => f (true,false) && f (false,true)
  | p => f p

def shiftFam (F : Family n) (i j : Fin n) : Family n :=
  fun s => sortPair (fun p => F (setPair i j s p)) (pairAt i j s)

theorem setPair_self (s : VertexSet n) (i j : Fin n) :
    setPair i j s (pairAt i j s) = s := by
  funext w
  by_cases hi : w = i <;> by_cases hj : w = j <;> simp_all [setPair,pairAt]

theorem setPair_override (s : VertexSet n) (i j : Fin n) (p q : PairState) :
    setPair i j (setPair i j s p) q = setPair i j s q := by
  funext w
  simp [setPair]
  grind

theorem shifted_at (s : VertexSet n) (i j : Fin n) (ne : i ≠ j) (p : PairState) :
    shiftFam F i j (setPair i j s p) = sortPair (fun q => F (setPair i j s q)) p := by
  simp [shiftFam,pairAt,setPair_override,setPair,Ne.symm ne]

private def pairSub (p q : PairState) :=
  (p.1 = true → q.1 = true) ∧ (p.2 = true → q.2 = true)

private theorem setPair_sub {s u : VertexSet n} (h : subsetOf s u) (hp : pairSub p q) (i j : Fin n) :
    subsetOf (setPair i j s p) (setPair i j u q) := by
  intro w hw
  by_cases hi : w = i <;> by_cases hj : w = j <;> simp_all [setPair,pairSub,subsetOf]

private theorem sortPair_mono {f g : PairState → Bool} {p q : PairState} (hp : pairSub p q)
    (h : ∀ x y, pairSub x y → f x = true → g y = true) :
    sortPair f p = true → sortPair g q = true := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [pairSub,sortPair] <;> grind [pairSub]

theorem shift_preserves_upset (F : Family n) (up : IsUpset F) (i j : Fin n) :
    IsUpset (shiftFam F i j) := by
  intro s u h
  apply sortPair_mono (p := pairAt i j s) (q := pairAt i j u) ⟨h i,h j⟩
  exact fun p q hp => up _ _ (setPair_sub h hp i j)

def setCard (s : VertexSet n) := (List.finRange n).countP s

def meetCard (s u : VertexSet n) := setCard (fun w => s w && u w)

def FamilyTIntersecting (F : Family n) (t : Nat) :=
  ∀ s u, F s = true → F u = true → t ≤ meetCard s u

private def pairCount (p q : PairState) :=
  (p.1 && q.1).toNat + (p.2 && q.2).toNat

private theorem sortPair_witness (f g : PairState → Bool) (p q : PairState)
    (hf : sortPair f p = true) (hg : sortPair g q = true) :
    ∃ x y, f x = true ∧ g y = true ∧ pairCount x y ≤ pairCount p q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [sortPair,Bool.and_eq_true,Bool.or_eq_true] at hf hg <;>
    first | exact ⟨_,_,hf,hg,by decide +kernel⟩ |
      (rcases hf with hf|hf <;> rcases hg with hg|hg <;> exact ⟨_,_,hf,hg,by decide +kernel⟩) |
      grind [pairCount]

private def outsidePair (i j : Fin n) := ((List.finRange n).erase i).erase j

private theorem pair_perm (i j : Fin n) (ne : i ≠ j) :
    (List.finRange n).Perm (i :: j :: outsidePair i j) :=
  (List.perm_cons_erase (List.mem_finRange i)).trans (List.Perm.cons i
    (List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm ne)).mpr (List.mem_finRange j))))

private theorem outside_ne (i j : Fin n) (hw : w ∈ outsidePair i j) : w ≠ i ∧ w ≠ j := by
  exact ⟨((List.nodup_finRange n).mem_erase_iff.mp (List.erase_subset hw)).1,
    (((List.nodup_finRange n).erase i).mem_erase_iff.mp hw).1⟩

private theorem meetCard_pair (i j : Fin n) (ne : i ≠ j) (s u : VertexSet n) (p q : PairState) :
    meetCard (setPair i j s p) (setPair i j u q) =
      pairCount p q + (outsidePair i j).countP (fun w => s w && u w) := by
  unfold meetCard setCard
  rw [(pair_perm i j ne).countP_eq]
  simp only [List.countP_cons]
  have h := List.Perm.countP_congr (List.Perm.refl (outsidePair i j))
    (p := fun w => setPair i j s p w && setPair i j u q w) (p' := fun w => s w && u w)
    (fun w hw => by simp [setPair,(outside_ne i j hw).1,(outside_ne i j hw).2])
  rw [h]
  cases p with | mk a b =>
    cases q with | mk c d =>
      cases a <;> cases b <;> cases c <;> cases d <;> simp [setPair,pairCount,Ne.symm ne] <;> omega

theorem shift_preserves_t_intersection (F : Family n) (ht : FamilyTIntersecting F t)
    (i j : Fin n) (lt : i < j) : FamilyTIntersecting (shiftFam F i j) t := by
  intro s u hs hu
  obtain ⟨x,y,hx,hy,le⟩ := sortPair_witness _ _ _ _ hs hu
  have h := ht _ _ hx hy
  rw [meetCard_pair i j (Fin.ne_of_lt lt)] at h
  have h' := meetCard_pair i j (Fin.ne_of_lt lt) s u (pairAt i j s) (pairAt i j u)
  rw [setPair_self,setPair_self] at h'
  omega

theorem pair_expansion (i j : Fin n) (ne : i ≠ j)
    (s : VertexSet n) (hi : s i = false) (hj : s j = false) (a b : Nat) (f : VertexSet n → Nat) :
    let g := fun p => f (setPair i j s p)
    cubeSum a b f [i,j] s = (b-a)*((b-a)*g (false,false)+a*g (false,true)) +
      a*((b-a)*g (true,false)+a*g (true,true)) := by
  let lift := setPair i j s
  have empty : s = lift (false,false) := by
    simpa [lift,pairAt,hi,hj] using (setPair_self s i j).symm
  have ins (v : Fin n) (w : Fin n) (h : v ≠ w) : (v == w) = false := beq_eq_false_iff_ne.mpr h
  have left : insertVertex i s = lift (true,false) := by
    funext w
    by_cases h : w = i
    · simp [h,lift,insertVertex,setPair]
    · by_cases h' : w = j <;> simp [lift,insertVertex,setPair,h,h',hj,ins,Ne.symm ne]
  have right : insertVertex j s = lift (false,true) := by
    funext w
    by_cases h : w = j
    · simp [h,lift,insertVertex,setPair,Ne.symm ne]
    · by_cases h' : w = i <;> simp [lift,insertVertex,setPair,h,h',hi,ins,ne]
  have both : insertVertex j (insertVertex i s) = lift (true,true) := by
    funext w
    by_cases h : w = i <;> by_cases h' : w = j <;> simp [lift,insertVertex,setPair,h,h',hi,hj,ins]
  simp only [cubeSum]
  rw [both,left,right]
  exact congrArg (fun z => (b-a)*((b-a)*f z+a*f (lift (false,true))) +
    a*((b-a)*f (lift (true,false))+a*f (lift (true,true)))) empty

private theorem pair_integral (F : Family n) (i j : Fin n) (ne : i ≠ j)
    (s : VertexSet n) (hi : s i = false) (hj : s j = false) (a b : Nat) :
    cubeSum a b (fun x => (shiftFam F i j x).toNat) [i,j] s =
      cubeSum a b (fun x => (F x).toNat) [i,j] s := by
  rw [pair_expansion i j ne s hi hj, pair_expansion i j ne s hi hj]
  simp only [shifted_at _ _ _ ne,sortPair]
  cases hl : F (setPair i j s (true,false)) <;> cases hr : F (setPair i j s (false,true)) <;>
    simp <;> grind

theorem shift_preserves_weight (F : Family n) (i j : Fin n) (lt : i < j) (a b : Nat) :
    familyWeight (shiftFam F i j) a b = familyWeight F a b := by
  have perm := (pair_perm i j (Fin.ne_of_lt lt)).trans
    (List.perm_append_comm (l₁ := [i,j]) (l₂ := outsidePair i j))
  rw [section_decomposition _ _ _ _ _ perm,section_decomposition _ _ _ _ _ perm]
  suffices ∀ (vs : List (Fin n)), (∀ w ∈ vs, w ≠ i ∧ w ≠ j) →
      ∀ s : VertexSet n, s i = false → s j = false →
      cubeSum a b (cubeSum a b (fun x => (shiftFam F i j x).toNat) [i,j]) vs s =
      cubeSum a b (cubeSum a b (fun x => (F x).toNat) [i,j]) vs s by
    exact this _ (fun _ hw => outside_ne i j hw) _ rfl rfl
  intro vs
  induction vs with
  | nil => intro _ s hi hj; exact pair_integral F i j (Fin.ne_of_lt lt) s hi hj a b
  | cons v vs ih =>
    intro outside s hi hj
    have hv := outside v (List.mem_cons_self ..)
    have tail := ih (fun w hw => outside w (List.mem_cons_of_mem _ hw))
    rw [cubeSum,cubeSum.eq_2 (f := cubeSum a b (fun x => (F x).toNat) [i,j]),tail s hi hj,tail (insertVertex v s)
      (by simp [insertVertex,beq_eq_false_iff_ne.mpr (Ne.symm hv.1),hi])
      (by simp [insertVertex,beq_eq_false_iff_ne.mpr (Ne.symm hv.2),hj])]

def indexSum (s : VertexSet n) :=
  ((List.finRange n).map (fun w => if s w then w.val else 0)).sum

def totalIndexSum (F : Family n) :=
  cubeSum 1 2 (fun s => (F s).toNat * indexSum s) (List.finRange n) (fun _ => false)

private theorem indexSum_pair (i j : Fin n) (ne : i ≠ j) (s : VertexSet n) (p : PairState) :
    indexSum (setPair i j s p) =
      (if p.1 then i.val else 0) + (if p.2 then j.val else 0) +
      ((outsidePair i j).map (fun w => if s w then w.val else 0)).sum := by
  unfold indexSum
  rw [((pair_perm i j ne).map _).sum_nat]
  simp only [List.map_cons,List.sum_cons]
  have eqn := List.map_congr_left (l := outsidePair i j) (f := fun w =>
    if setPair i j s p w then w.val else 0) (g := fun w => if s w then w.val else 0)
    (fun w hw => by simp [setPair,(outside_ne i j hw).1,(outside_ne i j hw).2])
  rw [eqn]
  simp [setPair,Ne.symm ne,Nat.add_assoc]

private def shiftLoss (F : Family n) (i j : Fin n) (s : VertexSet n) :=
  if F (setPair i j s (false,true)) && !(F (setPair i j s (true,false)))
    then j.val-i.val else 0

private theorem pair_cost (F : Family n) (i j : Fin n) (lt : i < j)
    (s : VertexSet n) (hi : s i = false) (hj : s j = false) :
    let sum := fun (G : Family n) => cubeSum 1 2 (fun x => (G x).toNat * indexSum x) [i,j] s
    sum (shiftFam F i j) + shiftLoss F i j s = sum F := by
  dsimp only
  simp only [pair_expansion i j (Fin.ne_of_lt lt) s hi hj,shifted_at _ _ _ (Fin.ne_of_lt lt),
    indexSum_pair i j (Fin.ne_of_lt lt), sortPair, shiftLoss]
  have h := lt
  change i.val < j.val at h
  cases hl : F (setPair i j s (true,false)) <;> cases hr : F (setPair i j s (false,true)) <;>
    simp <;> omega

private def chooseBits (vertices : List (Fin n)) (bits s : VertexSet n) : VertexSet n :=
  fun w => s w || (vertices.contains w && bits w)

private theorem cubeSum_ge_sample (f : VertexSet n → Nat) (vertices : List (Fin n))
    (bits s : VertexSet n) : f (chooseBits vertices bits s) ≤ cubeSum 1 2 f vertices s := by
  induction vertices generalizing s with
  | nil =>
    have eqn : chooseBits [] bits s = s := by funext w; simp [chooseBits]
    simp only [eqn,cubeSum,Nat.le_refl]
  | cons v vs ih =>
    cases hb : bits v
    · have eq : chooseBits (v::vs) bits s = chooseBits vs bits s := by
        funext w
        by_cases h : w = v
        · simp [chooseBits,h,hb]
        · simp [chooseBits,h]
      rw [eq,cubeSum]
      have := ih s
      omega
    · have eq : chooseBits (v::vs) bits s = chooseBits vs bits (insertVertex v s) := by
        funext w
        by_cases h : w = v
        · simp [chooseBits,h,hb,insertVertex]
        · simp [chooseBits,insertVertex,beq_eq_false_iff_ne.mpr h,h]
      rw [eq,cubeSum]
      have := ih (insertVertex v s)
      omega

private theorem shift_cost_eq (F : Family n) (i j : Fin n) (lt : i < j) :
    totalIndexSum (shiftFam F i j) + cubeSum 1 2 (shiftLoss F i j)
      (outsidePair i j) (fun _ => false) = totalIndexSum F := by
  have perm := (pair_perm i j (Fin.ne_of_lt lt)).trans
    (List.perm_append_comm (l₁ := [i,j]) (l₂ := outsidePair i j))
  unfold totalIndexSum
  rw [cubeSum_perm perm,cubeSum_perm (f := fun s => (F s).toNat * indexSum s) perm,
    cubeSum_append,cubeSum_append (f := fun s => (F s).toNat * indexSum s)]
  suffices ∀ (vs : List (Fin n)), (∀ w ∈ vs, w ≠ i ∧ w ≠ j) →
      ∀ s : VertexSet n, s i = false → s j = false →
      let sum := fun (G : Family n) => cubeSum 1 2
        (cubeSum 1 2 (fun x => (G x).toNat * indexSum x) [i,j]) vs s
      sum (shiftFam F i j) + cubeSum 1 2 (shiftLoss F i j) vs s = sum F by
    exact this _ (fun _ hw => outside_ne i j hw) _ rfl rfl
  intro vs
  induction vs with
  | nil => intro _ s hi hj; exact pair_cost F i j lt s hi hj
  | cons v vs ih =>
    intro outside s hi hj
    have hv := outside v (List.mem_cons_self ..)
    have tail := ih (fun w hw => outside w (List.mem_cons_of_mem _ hw))
    have h₁ := tail s hi hj
    have h₂ := tail (insertVertex v s)
      (by simp [insertVertex,beq_eq_false_iff_ne.mpr (Ne.symm hv.1),hi])
      (by simp [insertVertex,beq_eq_false_iff_ne.mpr (Ne.symm hv.2),hj])
    simp only [cubeSum,Nat.reduceSub,Nat.one_mul] at *
    omega

private theorem cost_lt_of_shift (F : Family n) (i j : Fin n) (lt : i < j)
    (changed : shiftFam F i j ≠ F) : totalIndexSum (shiftFam F i j) < totalIndexSum F := by
  have witness : ∃ s, F (setPair i j s (false,true)) = true ∧ F (setPair i j s (true,false)) = false := by
    apply Classical.byContradiction
    intro none
    apply changed
    funext s
    have hh : ¬(F (setPair i j s (false,true)) = true ∧ F (setPair i j s (true,false)) = false) :=
      fun hx => none ⟨s,hx⟩
    conv => rhs; rw [← setPair_self s i j]
    unfold shiftFam
    cases h : pairAt i j s with | mk a b =>
      cases a <;> cases b <;> simp_all [sortPair] <;> grind
  obtain ⟨s,hr,hl⟩ := witness
  let u := chooseBits (outsidePair i j) s (fun _ => false)
  have same (p : PairState) : setPair i j u p = setPair i j s p := by
    funext w
    by_cases hi : w = i <;> by_cases hj : w = j <;> simp [setPair,hi,hj]
    have hw : w ∈ outsidePair i j := (List.mem_erase_of_ne hj).mpr
      ((List.mem_erase_of_ne hi).mpr (List.mem_finRange w))
    simp [u,chooseBits,hw]
  have pos : 0 < shiftLoss F i j u := by
    simp [shiftLoss,same,hr,hl]
    exact Nat.sub_pos_of_lt lt
  have bound := cubeSum_ge_sample (shiftLoss F i j) (outsidePair i j) s (fun _ => false)
  have eq := shift_cost_eq F i j lt
  change shiftLoss F i j u ≤ _ at bound
  omega

def applyShifts (F : Family n) (steps : List (Fin n × Fin n)) :=
  steps.foldl (fun G ij => shiftFam G ij.1 ij.2) F

def FullyShifted (F : Family n) := ∀ i j, i < j → shiftFam F i j = F

theorem exists_fully_shifted (F : Family n) :
    ∃ steps : List (Fin n × Fin n), (∀ ij ∈ steps, ij.1 < ij.2) ∧ FullyShifted (applyShifts F steps) := by
  classical
  by_cases done : FullyShifted F
  · exact ⟨[],by simp,done⟩
  · unfold FullyShifted at done
    simp only [Classical.not_forall] at done
    obtain ⟨i,j,lt,changed⟩ := done
    obtain ⟨steps,legal,closed⟩ := exists_fully_shifted (shiftFam F i j)
    exact ⟨(i,j)::steps,by simpa using And.intro lt legal,closed⟩
termination_by totalIndexSum F
decreasing_by exact cost_lt_of_shift F i j lt changed

private theorem left_closed (closed : FullyShifted F) (hu : F u = true) (lt : i < j)
    (hi : u i = false) (hj : u j = true) : F (setPair i j u (true,false)) = true := by
  have h := shifted_at (F := F) u i j (Fin.ne_of_lt lt) (true,false)
  rw [closed _ _ lt] at h
  have eqn : setPair i j u (false,true) = u := by
    simpa [pairAt,hi,hj] using setPair_self u i j
  simpa [sortPair,eqn,hu] using h

/-- Scan the ordered vertices, storing unused earlier zeros. A matched one moves
to its partner in u, preserving membership. The balance counts unmatched ones. -/
theorem prefix_excess_ge (F : Family n) (inter : FamilyTIntersecting F t)
    (closed : FullyShifted F) (s : VertexSet n) (hs : F s = true) :
    ∃ k ≤ n, t + k ≤ 2*((List.finRange n).take k).countP s := by
  classical
  apply Classical.byContradiction
  intro nohit
  have cap (pre rest : List (Fin n)) (split : pre ++ rest = List.finRange n) :
      2*pre.countP s < t+pre.length := by
    have len := congrArg List.length split
    simp only [List.length_append,List.length_finRange] at len
    apply Nat.lt_of_not_ge
    intro high
    apply nohit ⟨pre.length,by omega,?_⟩
    simpa [← split] using high
  have ht := cap [] (List.finRange n) rfl
  suffices scan : ∀ (rest pre free : List (Fin n)) (u : VertexSet n),
      pre ++ rest = List.finRange n → free.Nodup →
      (∀ w ∈ free, w ∈ pre ∧ s w = false ∧ u w = false) →
      (∀ w ∈ rest, u w = s w) → F u = true →
      free.length + 2*pre.countP s = pre.length + pre.countP (fun w => s w && u w) →
      pre.countP (fun w => s w && u w) < t → False by
    exact scan _ [] [] s rfl (by simp) (by simp) (by simp) hs (by simp) (by simpa using ht)
  intro rest
  induction rest with
  | nil =>
    intro pre free u split _ _ _ hu _ low
    simp only [List.append_nil] at split
    subst pre
    exact Nat.not_lt_of_ge (inter s u hs hu) low
  | cons v vs ih =>
    intro pre free u split nd avail same hu bal low
    have order := List.pairwise_append.mp (split ▸ List.pairwise_lt_finRange n :
      (pre ++ v::vs).Pairwise (· < ·))
    have earlier (w) (hw : w ∈ pre) : w < v := order.2.2 _ hw _ (List.mem_cons_self ..)
    have later (w) (hw : w ∈ vs) : v < w := (List.pairwise_cons.mp order.2.1).1 _ hw
    have split' : (pre ++ [v]) ++ vs = List.finRange n := by simpa using split
    have curr := same v (List.mem_cons_self ..)
    have tail (w) (hw : w ∈ vs) := same w (List.mem_cons_of_mem _ hw)
    cases bit : s v with
    | false =>
      apply ih (pre ++ [v]) (v::free) u split'
      · exact List.nodup_cons.mpr ⟨fun hv => (Fin.lt_irrefl v) (earlier _ (avail _ hv).1),nd⟩
      · intro w hw
        rcases List.mem_cons.mp hw with eq|hw
        · subst w; simp [bit,curr]
        · obtain ⟨hp,hs,hu⟩ := avail w hw
          exact ⟨List.mem_append_left _ hp,hs,hu⟩
      · exact tail
      · exact hu
      · simp_all only [List.countP_append,List.countP_cons,List.countP_nil,Bool.false_and,
          Bool.false_eq_true,ite_false,List.length_append,List.length_cons,List.length_nil]
        omega
      · simpa [bit] using low
    | true =>
      cases free with
      | nil =>
        apply ih (pre ++ [v]) [] u split' (by simp) (by simp) tail hu
        · simp [bit,curr] at bal ⊢; omega
        · have bound := cap _ _ split'
          simp [bit,curr] at bal bound ⊢
          omega
      | cons w free =>
        obtain ⟨hp,ws,wu⟩ := avail w (List.mem_cons_self ..)
        have wv := earlier _ hp
        let u' := setPair w v u (true,false)
        have updated := left_closed closed hu wv wu (curr.trans bit)
        have stable (x) (hx : x ∈ pre) : (s x && u' x) = (s x && u x) := by
          by_cases eq : x = w
          · simp [eq,ws]
          · simp [u',setPair,eq,Fin.ne_of_lt (earlier x hx)]
        have count := List.countP_congr (l := pre) (p := fun x => s x && u' x)
          (q := fun x => s x && u x) (fun x hx => by rw [stable x hx])
        have uv : u' v = false := by simp [u',setPair,Fin.ne_of_gt wv]
        apply ih (pre ++ [v]) free u' split' (List.nodup_cons.mp nd).2
        · intro x hx
          obtain ⟨xp,xs,xu⟩ := avail _ (List.mem_cons_of_mem _ hx)
          have xw : x ≠ w := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hx)
          exact ⟨List.mem_append_left _ xp,xs,by simp [u',setPair,xw,Fin.ne_of_lt (earlier _ xp),xu]⟩
        · intro x hx
          have vx := later _ hx
          simp [u',setPair,Fin.ne_of_gt (Fin.lt_trans wv vx),Fin.ne_of_gt vx,tail _ hx]
        · exact updated
        · simp [count,bit,uv] at bal ⊢
          omega
        · simpa [bit,uv,count] using low

/-- The remaining distance decreases on a one and increases on a zero.
Distance zero is absorbing. -/
def hits : List (Fin n) → VertexSet n → Nat → Bool
  | [], _, d => decide (d = 0)
  | _::_, _, 0 => true
  | v::vs, s, d+1 => hits vs s (if s v then d else d+2)

private theorem hits_zero (vs : List (Fin n)) (s : VertexSet n) : hits vs s 0 = true := by
  cases vs <;> rfl

private theorem hits_of_prefix (vs : List (Fin n)) (s : VertexSet n) (d k : Nat)
    (h : d+k ≤ 2*(vs.take k).countP s) : hits vs s d = true := by
  induction vs generalizing d k with
  | nil => simp at h; simp [hits,h.1]
  | cons v vs ih =>
    cases d with
    | zero => rfl
    | succ d =>
      cases k with
      | zero => simp at h
      | succ k =>
        cases hv : s v <;> simp [hits,hv] <;> apply ih (k := k) <;>
          simp [hv] at h <;> omega

def walkMass (a q : Nat) : Nat → Nat → Nat
  | 0,d => if d=0 then 1 else 0
  | m+1,0 => (a+q)^(m+1)
  | m+1,d+1 => q*walkMass a q m (d+2) + a*walkMass a q m d

private theorem walk_zero (a q m : Nat) : walkMass a q m 0 = (a+q)^m := by
  cases m <;> simp [walkMass]

private theorem walk_le (a q m d : Nat) : walkMass a q m d ≤ (a+q)^m := by
  induction m generalizing d with
  | zero => simp [walkMass]; split <;> omega
  | succ m ih =>
    cases d with
    | zero => exact Nat.le_refl _
    | succ d =>
      have h := Nat.add_le_add (Nat.mul_le_mul_left q (ih (d+2))) (Nat.mul_le_mul_left a (ih d))
      simpa [walkMass,Nat.pow_succ,← Nat.add_mul,Nat.add_comm,Nat.mul_comm] using h

/-- The first-hit recursion pairs a walk with the walk obtained by reversing
all bits up to its first hit. The free suffix has the same total weight. -/
theorem first_hit_ratio (a q m d : Nat) (ha : 0 < a) (hq : 0 < q) :
    walkMass a q m d * q^d = walkMass q a m d * a^d := by
  induction m generalizing d with
  | zero => cases d <;> simp [walkMass]
  | succ m ih =>
    cases d with
    | zero => simp [walkMass,Nat.add_comm]
    | succ d =>
      have hi := ih (d+2)
      have lo := ih d
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha hq)
      simp only [walkMass,Nat.add_mul,Nat.pow_succ] at hi ⊢
      have h₁ := congrArg (· * a) hi
      have h₂ := congrArg (· * (a*q*q*a)) lo
      grind

private theorem hit_integral (vs : List (Fin n)) (nd : vs.Nodup) (s : VertexSet n)
    (fresh : ∀ w ∈ vs, s w = false) (hab : a ≤ b) (d : Nat) :
    cubeSum a b (fun x => (hits vs x d).toNat) vs s = walkMass a (b-a) vs.length d := by
  induction vs generalizing s d with
  | nil => cases d <;> simp [cubeSum,hits,walkMass]
  | cons v vs ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have ne (w) (hw : w ∈ vs) : w ≠ v := fun eq => out (eq ▸ hw)
    have tail (w) (hw : w ∈ vs) := fresh w (List.mem_cons_of_mem _ hw)
    have set (bit : Bool) (w) (hw : w ∈ vs) (x : VertexSet n) (h : x v = bit) :
        insertVertex w x v = bit := by simp [insertVertex,beq_eq_false_iff_ne.mpr (Ne.symm (ne w hw)),h]
    cases d with
    | zero =>
      simp only [hits_zero, Bool.toNat_true,cubeSum_const hab, Nat.mul_one,walk_zero,
        Nat.add_sub_of_le hab]
    | succ d =>
      rw [cubeSum]
      have off := cubeSum_congr_at (a := a) (b := b) vs s (fresh v (List.mem_cons_self ..))
        (set false) (fun x => (hits (v::vs) x (d+1)).toNat) (fun x => (hits vs x (d+2)).toNat)
        (fun x hx => by simp [hits,hx])
      have onbit : insertVertex v s v = true := by simp [insertVertex]
      have on := cubeSum_congr_at (a := a) (b := b) vs (insertVertex v s) onbit (set true)
        (fun x => (hits (v::vs) x (d+1)).toNat) (fun x => (hits vs x d).toNat)
        (fun x hx => by simp [hits,hx])
      rw [off,on, ih nd s tail,ih nd (insertVertex v s)
        (fun w hw => by simp [insertVertex,beq_eq_false_iff_ne.mpr (ne w hw),tail w hw])]
      rfl

private theorem initial_star_weight (vs : List (Fin n)) (nd : vs.Nodup) (s : VertexSet n)
    (fresh : ∀ w ∈ vs, s w = false) (hab : a ≤ b) (k : Nat) (hk : k ≤ vs.length) :
    cubeSum a b (fun x => ((vs.take k).all x).toNat) vs s = a^k*b^(vs.length-k) := by
  induction vs generalizing k s with
  | nil => have : k = 0 := by simpa using hk
           simp [this,cubeSum]
  | cons v vs ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have ne (w) (hw : w ∈ vs) : w ≠ v := fun eq => out (eq ▸ hw)
    have tail (w) (hw : w ∈ vs) := fresh w (List.mem_cons_of_mem _ hw)
    have set (bit : Bool) (w) (hw : w ∈ vs) (x : VertexSet n) (h : x v = bit) :
        insertVertex w x v = bit := by simp [insertVertex,beq_eq_false_iff_ne.mpr (Ne.symm (ne w hw)),h]
    cases k with
    | zero => simp [cubeSum_const hab]
    | succ k =>
      rw [cubeSum]
      let f := fun x : VertexSet n => (((v::vs).take (k+1)).all x).toNat
      have off := cubeSum_congr_at (a := a) (b := b) vs s (fresh v (List.mem_cons_self ..))
        (set false) f (fun _ => 0) (fun x hx => by simp [f,hx])
      have onbit : insertVertex v s v = true := by simp [insertVertex]
      have on := cubeSum_congr_at (a := a) (b := b) vs (insertVertex v s) onbit (set true)
        f (fun x => ((vs.take k).all x).toNat) (fun x hx => by simp [f,hx])
      dsimp only [f] at off on
      rw [off,on,cubeSum_const hab,ih nd _ (fun w hw => by simp
        [insertVertex,beq_eq_false_iff_ne.mpr (ne w hw),tail w hw]) k (by simpa using hk)]
      simp [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm]

/-- Subtract the mass of walks starting with t ones from the mass hitting +t. -/
theorem reflect_first_hit (F : Family n) (inter : FamilyTIntersecting F t)
    (closed : FullyShifted F) (ht : t ≤ n) (ha : 0 < a) (hab : a < b) :
    let B := (List.finRange n).take t
    familyWeight (fun s => F s && !B.all s) a b * (b-a)^t * b^t ≤
      a^t * (b^t-(b-a)^t) * b^n := by
  let vs := List.finRange n
  let B := vs.take t
  let start : VertexSet n := fun _ => false
  let miss := fun s => F s && !B.all s
  have blen : B.length = t := by simp [B,vs,Nat.min_eq_left ht]
  have hh : ∀ s : VertexSet n, (miss s).toNat + (B.all s).toNat ≤ (hits vs s t).toNat := by
    intro s
    by_cases star : B.all s = true
    · have card : B.countP s = t := ((List.countP_eq_length).mpr (List.all_eq_true.mp star)).trans blen
      have hit := hits_of_prefix vs s t t (by change t+t ≤ 2*B.countP s; omega)
      simp [miss,star,hit]
    · cases hf : F s
      · simp [miss,hf,star]
      · obtain ⟨k,_,hk⟩ := prefix_excess_ge F inter closed s hf
        simp [miss,hf,star,hits_of_prefix vs s t k hk]
  have h := cubeSum_mono (a := a) (b := b) hh vs start
  rw [← cubeSum_add] at h
  have len : vs.length = n := List.length_finRange
  have star := initial_star_weight vs (List.nodup_finRange n) start (by simp [start])
    (Nat.le_of_lt hab) t (by simpa [len] using ht)
  change cubeSum a b (fun x => (B.all x).toNat) vs start = _ at star
  rw [star,hit_integral vs (List.nodup_finRange n) start (by simp [start]) (Nat.le_of_lt hab),len] at h
  change familyWeight miss a b + a^t*b^(n-t) ≤ _ at h
  have ratio := first_hit_ratio a (b-a) n t ha (Nat.sub_pos_of_lt hab)
  have bound := Nat.mul_le_mul_right (a^t) (walk_le (b-a) a n t)
  rw [Nat.sub_add_cancel (Nat.le_of_lt hab)] at bound
  have scaled := Nat.mul_le_mul_right (b^t) (Nat.le_trans (Nat.mul_le_mul_right ((b-a)^t) h)
    (Nat.le_trans (Nat.le_of_eq ratio) bound))
  have prod : b^(n-t)*b^t = b^n := by rw [← Nat.pow_add,Nat.sub_add_cancel ht]
  have eqn : a^t*b^(n-t)*(b-a)^t*b^t = a^t*(b-a)^t*b^n := by
    rw [← prod]
    ac_rfl
  change familyWeight miss a b * (b-a)^t * b^t ≤ _
  rw [Nat.mul_sub,Nat.sub_mul]
  simp only [Nat.add_mul,eqn] at scaled
  have perm : b^n*a^t*b^t = a^t*b^t*b^n := by ac_rfl
  omega

/-- Bitstrings whose walk reaches a target at distance d, in the specified direction. -/
def hitsBits (towards : Bool) : Nat → List Bool → Bool
  | 0,_ => true
  | _+1,[] => false
  | d+1,b::bs => hitsBits towards (if b == towards then d else d+2) bs

/-- Flip every bit through the first hit and copy the remaining suffix. -/
def reflectBits (towards : Bool) : Nat → List Bool → List Bool
  | 0,bs => bs
  | _+1,[] => []
  | d+1,b::bs => (!b)::reflectBits towards (if b == towards then d else d+2) bs

theorem hitsBits_coordinates (vs : List (Fin n)) (s : VertexSet n) (d : Nat) :
    hitsBits true d (vs.map s) = hits vs s d := by
  induction vs generalizing d with
  | nil => cases d <;> rfl
  | cons v vs ih =>
    cases d with
    | zero => rfl
    | succ d => cases h : s v <;> simp [hitsBits,hits,h,ih]

theorem reflectBits_length (bs : List Bool) (dir : Bool) (d : Nat) :
    (reflectBits dir d bs).length = bs.length := by
  induction bs generalizing d with
  | nil => cases d <;> rfl
  | cons b bs ih => cases d <;> simp [reflectBits,ih]

theorem reflectBits_hits (bs : List Bool) (dir : Bool) (d : Nat) :
    hitsBits (!dir) d (reflectBits dir d bs) = hitsBits dir d bs := by
  induction bs generalizing d with
  | nil => cases d <;> rfl
  | cons b bs ih =>
    cases d with
    | zero => rfl
    | succ d => cases b <;> cases dir <;> simpa [hitsBits,reflectBits] using ih _

theorem reflectBits_inverse (bs : List Bool) (dir : Bool) (d : Nat) :
    reflectBits (!dir) d (reflectBits dir d bs) = bs := by
  induction bs generalizing d with
  | nil => cases d <;> rfl
  | cons b bs ih =>
    cases d with
    | zero => rfl
    | succ d => cases b <;> cases dir <;> simp [reflectBits] <;> apply ih

theorem reflectBits_ones (bs : List Bool) (d : Nat) (hit : hitsBits true d bs = true) :
    bs.countP id = (reflectBits true d bs).countP id + d := by
  induction bs generalizing d with
  | nil => cases d <;> simp_all [hitsBits,reflectBits]
  | cons b bs ih =>
    cases d with
    | zero => simp [reflectBits]
    | succ d =>
      cases b <;> simp only [hitsBits,Bool.false_beq,Bool.not_true,Bool.false_eq_true,ite_false,
        beq_self_eq_true,ite_true] at hit <;>
        simp [reflectBits,ih _ hit] <;> omega

end HypergraphColoring
