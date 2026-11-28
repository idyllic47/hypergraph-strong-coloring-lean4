import Std

namespace HypergraphColoring

abbrev VertexSet (n : Nat) := Fin n → Bool
abbrev Family (n : Nat) := VertexSet n → Bool

def subsetOf (s u : VertexSet n) := ∀ v, s v = true → u v = true

def IsUpset (F : Family n) := ∀ s u, subsetOf s u → F s = true → F u = true

def insertVertex (v : Fin n) (s : VertexSet n) : VertexSet n :=
  fun w => (w == v) || s w

/-- Integrate a natural-valued function by exposing coordinates in list order.
The initial set records the coordinates already fixed to true. -/
def cubeSum (a b : Nat) (f : VertexSet n → Nat) : List (Fin n) → VertexSet n → Nat
  | [], s => f s
  | v :: vs, s => (b-a) * cubeSum a b f vs s + a * cubeSum a b f vs (insertVertex v s)

def familyWeight (F : Family n) (a b : Nat) :=
  cubeSum a b (fun s => (F s).toNat) (List.finRange n) (fun _ => false)

theorem cubeSum_const (hab : a ≤ b) (vs : List (Fin n)) (s : VertexSet n) (c : Nat) :
    cubeSum a b (fun _ => c) vs s = b^vs.length * c := by
  induction vs generalizing s with
  | nil => simp [cubeSum]
  | cons v vs ih =>
    simp only [cubeSum, List.length_cons, ih, ← Nat.add_mul, Nat.sub_add_cancel hab,
      Nat.pow_succ]
    ac_rfl

theorem weight_sum (n a b : Nat) (hab : a ≤ b) :
    familyWeight (fun _ : VertexSet n => true) a b = b^n := by
  simpa [familyWeight] using cubeSum_const hab (List.finRange n) (fun _ => false) 1

theorem cubeSum_mono {f g : VertexSet n → Nat} (h : ∀ s, f s ≤ g s)
    (vs : List (Fin n)) (s : VertexSet n) :
    cubeSum a b f vs s ≤ cubeSum a b g vs s := by
  induction vs generalizing s with
  | nil => exact h s
  | cons v vs ih => exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (Nat.mul_le_mul_left _ (ih _))

theorem cubeSum_append (xs ys : List (Fin n)) (f : VertexSet n → Nat) (s) :
    cubeSum a b f (xs ++ ys) s = cubeSum a b (cubeSum a b f ys) xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons v vs ih => simp [cubeSum, ih]

theorem cubeSum_perm {xs ys : List (Fin n)} (h : xs.Perm ys) (f : VertexSet n → Nat) (s) :
    cubeSum a b f xs s = cubeSum a b f ys s := by
  induction h generalizing s with
  | nil => rfl
  | cons v h ih => simp [cubeSum, ih]
  | swap x y vs =>
    have commute : insertVertex x (insertVertex y s) = insertVertex y (insertVertex x s) := by
      funext z
      simp [insertVertex, Bool.or_left_comm]
    simp only [cubeSum, commute]
    grind
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ s).trans (ih₂ s)

/-- The partition lists enumerate the chosen section coordinates and their complement. -/
theorem section_decomposition (F : Family n) (a b : Nat) (inside outside : List (Fin n))
    (h : (List.finRange n).Perm (inside ++ outside)) :
    familyWeight F a b = cubeSum a b
      (cubeSum a b (fun s => (F s).toNat) outside) inside (fun _ => false) :=
  (cubeSum_perm h _ _).trans (cubeSum_append ..)

private theorem cubeSum_mono_start (F : Family n) (up : IsUpset F) (vs : List (Fin n))
    {s u : VertexSet n} (h : subsetOf s u) :
    cubeSum a b (fun x => (F x).toNat) vs s ≤ cubeSum a b (fun x => (F x).toNat) vs u := by
  induction vs generalizing s u with
  | nil =>
    have := up s u h
    cases hs : F s <;> cases hu : F u <;> simp_all [cubeSum]
  | cons v vs ih =>
    apply Nat.add_le_add (Nat.mul_le_mul_left _ (ih h)) (Nat.mul_le_mul_left _ (ih ?_))
    intro w hw
    simp only [insertVertex, Bool.or_eq_true, beq_iff_eq] at hw ⊢
    exact hw.imp_right (h w)

private theorem mix_mono {x y q r d : Nat} (hxy : x ≤ y) (hq : q ≤ r) (hr : r ≤ d) :
    (d-q)*x + q*y ≤ (d-r)*x + r*y := by
  have h := Nat.mul_le_mul_right (y-x) hq
  have hx : x+(y-x) = y := by omega
  have hd : d-q+q = d := by omega
  have hd' : d-r+r = d := by omega
  rw [← hx, Nat.mul_add, Nat.mul_add r, ← Nat.add_assoc, ← Nat.add_assoc,
    ← Nat.add_mul, ← Nat.add_mul, hd, hd']
  exact Nat.add_le_add_left h _

theorem bias_mono (F : Family n) (up : IsUpset F) {a₁ b₁ a₂ b₂ : Nat}
    (_h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (_pos₁ : 0 < b₁) (_pos₂ : 0 < b₂)
    (order : a₁*b₂ ≤ a₂*b₁) :
    familyWeight F a₁ b₁ * b₂^n ≤ familyWeight F a₂ b₂ * b₁^n := by
  let f := fun s => (F s).toNat
  suffices ∀ (vs : List (Fin n)) (s : VertexSet n),
      cubeSum a₁ b₁ f vs s * b₂^vs.length ≤ cubeSum a₂ b₂ f vs s * b₁^vs.length by
    simpa [familyWeight, f] using this (List.finRange n) (fun _ => false)
  intro vs
  induction vs with
  | nil => simp [cubeSum]
  | cons v vs ih =>
    intro s
    let X := fun u => cubeSum a₂ b₂ f vs u * b₁^vs.length
    have xy : X s ≤ X (insertVertex v s) := Nat.mul_le_mul_right _ (cubeSum_mono_start F up vs
      (fun w hw => by simp [insertVertex,hw]))
    have hm := mix_mono (d := b₁*b₂) xy order (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right b₁ h₂)
    have left := Nat.add_le_add (Nat.mul_le_mul_left ((b₁-a₁)*b₂) (ih s))
      (Nat.mul_le_mul_left (a₁*b₂) (ih (insertVertex v s)))
    have e₁ : b₁*b₂-a₁*b₂ = (b₁-a₁)*b₂ := (Nat.sub_mul ..).symm
    have e₂ : b₁*b₂-a₂*b₁ = (b₂-a₂)*b₁ := by rw [Nat.sub_mul,Nat.mul_comm b₂]
    rw [e₁,e₂] at hm
    have hh := Nat.le_trans left hm
    simp only [cubeSum,List.length_cons,Nat.pow_succ]
    dsimp [X] at hh
    simpa only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

def CrossIntersecting (G D : Family n) :=
  ∀ s u, G s = true → D u = true → ∃ v, s v = true ∧ u v = true

theorem complement_coupling (G D : Family n) (cross : CrossIntersecting G D)
    (a b : Nat) (hab : a ≤ b) :
    familyWeight G a b + familyWeight D (b-a) b ≤ b^n := by
  suffices ∀ (vs : List (Fin n)), vs.Nodup → ∀ s u : VertexSet n,
      (∀ w ∈ vs, s w = false ∧ u w = false) → (∀ w, s w = true → u w = false) →
      cubeSum a b (fun x => (G x).toNat) vs s +
        cubeSum (b-a) b (fun x => (D x).toNat) vs u ≤ b^vs.length by
    simpa [familyWeight] using this (List.finRange n) (List.nodup_finRange n)
      (fun _ => false) (fun _ => false) (by simp) (by simp)
  intro vs
  induction vs with
  | nil =>
    intro _ s u _ disj
    have incompatible (hs : G s = true) (hu : D u = true) : False := by
      obtain ⟨v,hv,hv'⟩ := cross _ _ hs hu
      simp [disj v hv] at hv'
    cases hs : G s <;> cases hu : D u <;> simp_all [cubeSum]
  | cons v vs ih =>
    intro nd s u fresh disj
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have clean := fresh v (List.mem_cons_self ..)
    have tail (w) (hw : w ∈ vs) := fresh w (List.mem_cons_of_mem _ hw)
    have ne (w) (hw : w ∈ vs) : w ≠ v := fun eq => out (eq ▸ hw)
    have left := ih nd s (insertVertex v u)
      (fun w hw => by simp [insertVertex, ne w hw, (tail w hw).1, (tail w hw).2])
      (fun w hw => by
        have hne : w ≠ v := fun eq => by subst w; simp [clean.1] at hw
        simp [insertVertex,hne,disj w hw])
    have right := ih nd (insertVertex v s) u
      (fun w hw => by simp [insertVertex, ne w hw, (tail w hw).1, (tail w hw).2])
      (fun w hw => by
        by_cases eq : w = v
        · exact eq ▸ clean.2
        · exact disj _ (by simpa [insertVertex,eq] using hw))
    have bound := Nat.add_le_add (Nat.mul_le_mul_left (b-a) left) (Nat.mul_le_mul_left a right)
    rw [← Nat.add_mul,Nat.sub_add_cancel hab] at bound
    simp only [cubeSum,List.length_cons,Nat.pow_succ,show b-(b-a)=a by omega]
    simpa only [Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.mul_comm] using bound

/-- Sum of event counts with multiplicity over a finite sample space. -/
def badCount (samples : List α) (events : List β) (bad : β → α → Bool) :=
  (events.map (fun e => samples.countP (bad e))).sum

private theorem badCount_cons (x : α) (xs : List α) (es : List β) (bad : β → α → Bool) :
    badCount (x::xs) es bad = es.countP (fun e => bad e x) + badCount xs es bad := by
  induction es with
  | nil => simp [badCount]
  | cons e es ih =>
    simp only [badCount, List.map_cons, List.sum_cons] at *
    rw [ih]
    simp only [List.countP_cons]
    omega

theorem exists_good_coloring_of_bad_sum_lt (samples : List (Fin n → Fin K)) (events : List β)
    (bad : β → (Fin n → Fin K) → Bool) (h : badCount samples events bad < samples.length) :
    ∃ c ∈ samples, ∀ e ∈ events, bad e c = false := by
  induction samples with
  | nil => simp at h
  | cons c cs ih =>
    by_cases good : ∀ e ∈ events, bad e c = false
    · exact ⟨c,List.mem_cons_self ..,good⟩
    · have pos : 0 < events.countP (fun e => bad e c) := by
        apply List.countP_pos_iff.mpr
        grind
      rw [badCount_cons, List.length_cons] at h
      obtain ⟨x,hx,hg⟩ := ih (by omega)
      exact ⟨x,List.mem_cons_of_mem _ hx,hg⟩

/-- Integrate a function of two sets using independent rational biases. -/
def pairSum (a b c d : Nat) (f : VertexSet n → VertexSet n → Nat) :
    List (Fin n) → VertexSet n → VertexSet n → Nat
  | [], s, u => f s u
  | v::vs, s, u =>
    let rest := pairSum a b c d f vs
    (b-a) * ((d-c)*rest s u + c*rest s (insertVertex v u)) +
      a * ((d-c)*rest (insertVertex v s) u + c*rest (insertVertex v s) (insertVertex v u))

private theorem pairSum_product_bound (f : VertexSet n → VertexSet n → Nat)
    (g h : VertexSet n → Nat) (le : ∀ s u, f s u ≤ g s * h u)
    (vs : List (Fin n)) (s u : VertexSet n) :
    pairSum a b c d f vs s u ≤ cubeSum a b g vs s * cubeSum c d h vs u := by
  induction vs generalizing s u with
  | nil => exact le s u
  | cons v vs ih =>
    unfold pairSum cubeSum
    dsimp only
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ (ih s u)) (Nat.mul_le_mul_left _ (ih s (insertVertex v u)))))
      (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (ih (insertVertex v s) u))
        (Nat.mul_le_mul_left _ (ih (insertVertex v s) (insertVertex v u))))))
    exact Nat.le_of_eq (by grind)

private def mergeSets (unionMode : Bool) (s u : VertexSet n) : VertexSet n :=
  fun v => if unionMode then s v || u v else s v && u v

private def mergeNum (mode : Bool) (a b c d : Nat) :=
  if mode then (b-a)*c + a*(d-c) + a*c else a*c

private theorem pairSum_merge (mode : Bool) (a b c d : Nat) (hab : a ≤ b) (hcd : c ≤ d)
    (f : VertexSet n → Nat) (vs : List (Fin n)) (nd : vs.Nodup) (s u : VertexSet n)
    (fresh : ∀ w ∈ vs, s w = false ∧ u w = false) :
    pairSum a b c d (fun x y => f (mergeSets mode x y)) vs s u =
      cubeSum (mergeNum mode a b c d) (b*d) f vs (mergeSets mode s u) := by
  induction vs generalizing s u with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have clean := fresh v (List.mem_cons_self ..)
    have tail (w) (hw : w ∈ vs) := fresh w (List.mem_cons_of_mem _ hw)
    have ne (w) (hw : w ∈ vs) : w ≠ v := fun eq => out (eq ▸ hw)
    simp only [pairSum, cubeSum]
    rw [ih nd s u tail, ih nd s (insertVertex v u) (by
          intro w hw; simp [insertVertex, ne w hw, (tail w hw).1, (tail w hw).2]),
        ih nd (insertVertex v s) u (by
          intro w hw; simp [insertVertex, ne w hw, (tail w hw).1, (tail w hw).2]),
        ih nd (insertVertex v s) (insertVertex v u) (by
          intro w hw; simp [insertVertex, ne w hw, (tail w hw).1, (tail w hw).2])]
    have total : (b-a)*(d-c) + (b-a)*c + a*(d-c) + a*c = b*d := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hcd,
        Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hcd, ← Nat.add_mul, Nat.sub_add_cancel hab]
    have swapLeft : mergeSets mode (insertVertex v s) u =
        (if mode then insertVertex v (mergeSets mode s u) else mergeSets mode s u) := by
      funext w
      by_cases eq : w = v
      · subst w; cases mode <;> simp [mergeSets,insertVertex,clean.1,clean.2]
      · have off : (w == v) = false := beq_eq_false_iff_ne.mpr eq
        cases mode <;> simp [mergeSets,insertVertex,off]
    have swapRight : mergeSets mode s (insertVertex v u) =
        (if mode then insertVertex v (mergeSets mode s u) else mergeSets mode s u) := by
      funext w
      by_cases eq : w = v
      · subst w; cases mode <;> simp [mergeSets,insertVertex,clean.1,clean.2]
      · have off : (w == v) = false := beq_eq_false_iff_ne.mpr eq
        cases mode <;> simp [mergeSets,insertVertex,off]
    have swapBoth : mergeSets mode (insertVertex v s) (insertVertex v u) =
        insertVertex v (mergeSets mode s u) := by
      funext w
      by_cases eq : w = v
      · subst w; cases mode <;> simp [mergeSets,insertVertex,clean.1,clean.2]
      · have off : (w == v) = false := beq_eq_false_iff_ne.mpr eq
        cases mode <;> simp [mergeSets,insertVertex,off]
    rw [swapLeft, swapRight, swapBoth]
    cases mode <;> simp only [mergeNum, Bool.false_eq_true, ite_false, ite_true]
    · rw [show b*d-a*c = (b-a)*(d-c)+(b-a)*c+a*(d-c) by omega]
      grind
    · rw [show b*d-((b-a)*c+a*(d-c)+a*c) = (b-a)*(d-c) by omega]
      grind

private theorem binary_product (mode : Bool) (F : Family n)
    (closure : ∀ s u, F (mergeSets mode s u) = true → F s = true ∧ F u = true)
    (a b c d : Nat) (hab : a ≤ b) (hcd : c ≤ d) :
    familyWeight F (mergeNum mode a b c d) (b*d) ≤ familyWeight F a b * familyWeight F c d := by
  let f := fun s => (F s).toNat
  have h := pairSum_product_bound (a := a) (b := b) (c := c) (d := d)
    (fun s u => f (mergeSets mode s u)) f f (by
      intro s u
      have := closure s u
      cases h : F (mergeSets mode s u) <;> simp_all [f])
    (List.finRange n) (fun _ => false) (fun _ => false)
  rw [pairSum_merge mode a b c d hab hcd f _ (List.nodup_finRange n) _ _ (by simp)] at h
  cases mode <;> exact h

private theorem power_intersection (D : Family n) (up : IsUpset D) (c b k : Nat) (hc : c ≤ b) :
    familyWeight D (c^k) (b^k) ≤ (familyWeight D c b)^k := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero]
    have h := cubeSum_mono (a := 1) (b := 1) (f := fun s => (D s).toNat) (g := fun _ => 1)
      (by intro s; cases D s <;> decide +kernel) (List.finRange n) (fun _ => false)
    simpa [familyWeight,cubeSum_const] using h
  | succ k ih =>
    simp only [Nat.pow_succ]
    apply Nat.le_trans (binary_product false D (fun s u h => ⟨
      up _ s (fun w hw => (Bool.and_eq_true_iff.mp hw).1) h,
      up _ u (fun w hw => (Bool.and_eq_true_iff.mp hw).2) h⟩)
      _ _ _ _ (Nat.pow_le_pow_left hc k) hc)
    exact Nat.mul_le_mul_right _ ih

theorem intersection_product_bound (D G : Family n) (up : IsUpset D) {a b r q : Nat} (k : Nat)
    (_hab : a ≤ b) (hb : 0 < b) (hr : r ≤ q) (hq : 0 < q)
    (bias : r*b^k ≤ (b-a)^k*q)
    (mass : familyWeight D (b-a) b ≤ b^n - familyWeight G a b) :
    familyWeight D r q * (b^n)^k ≤ q^n * (b^n-familyWeight G a b)^k := by
  have mono := bias_mono D up hr (Nat.pow_le_pow_left (Nat.sub_le b a) k) hq (Nat.pow_pos hb) bias
  have prod := power_intersection D up (b-a) b k (Nat.sub_le ..)
  have bound := Nat.mul_le_mul_right (q^n) (Nat.le_trans prod (Nat.pow_le_pow_left mass k))
  rw [← Nat.pow_mul,Nat.mul_comm k n,Nat.pow_mul] at mono
  exact Nat.le_trans (Nat.le_trans mono bound) (Nat.le_of_eq (Nat.mul_comm ..))

theorem familyWeight_complement (F : Family n) (a b : Nat) (hab : a ≤ b) :
    familyWeight F a b + familyWeight (fun s => !(F s)) a b = b^n := by
  suffices ∀ (vs : List (Fin n)) s, cubeSum a b (fun x => (F x).toNat) vs s +
      cubeSum a b (fun x => (!(F x)).toNat) vs s = b^vs.length by
    simpa [familyWeight] using this (List.finRange n) (fun _ => false)
  intro vs
  induction vs with
  | nil => intro s; cases h : F s <;> simp [cubeSum,h]
  | cons v vs ih =>
    intro s
    have h := congrArg (fun z => (b-a)*z + a*(cubeSum a b (fun x => (F x).toNat) vs (insertVertex v s) +
      cubeSum a b (fun x => (!(F x)).toNat) vs (insertVertex v s))) (ih s)
    conv at h => rhs; rw [ih (insertVertex v s)]
    rw [← Nat.add_mul, Nat.sub_add_cancel hab] at h
    simpa only [cubeSum, List.length_cons, Nat.pow_succ, Nat.mul_add, Nat.mul_comm,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

/-- All inputs must miss the upset when their union misses it. -/
theorem union_product_bound (G : Family n) (up : IsUpset G) (a b k : Nat) (hab : a ≤ b) :
    familyWeight (fun s => !(G s)) (b^k-(b-a)^k) (b^k) ≤
      (b^n-familyWeight G a b)^k := by
  let F : Family n := fun s => !(G s)
  have closure : ∀ s u, F (mergeSets true s u) = true → F s = true ∧ F u = true := by
    intro s u h
    have hs := up s (mergeSets true s u) (fun w hw => by simp [mergeSets,hw])
    have hu := up u (mergeSets true s u) (fun w hw => by simp [mergeSets,hw])
    simp_all [F]
  have comp := familyWeight_complement G a b hab
  change familyWeight G a b + familyWeight F a b = _ at comp
  rw [show b^n-familyWeight G a b = familyWeight F a b by omega]
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.sub_self]
    have h := cubeSum_mono (a := 0) (b := 1) (f := fun s => (F s).toNat) (g := fun _ => 1)
      (by intro s; cases F s <;> decide +kernel) (List.finRange n) (fun _ => false)
    simpa [familyWeight,cubeSum_const,F] using h
  | succ k ih =>
    let x := b^k
    let y := (b-a)^k
    have le : y ≤ x := Nat.pow_le_pow_left (Nat.sub_le ..) k
    have h := binary_product true F closure (x-y) x a b (Nat.sub_le ..) hab
    have eqn : mergeNum true (x-y) x a b = x*b-y*(b-a) := by
      simp only [mergeNum,ite_true,show x-(x-y)=y by omega]
      rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hab, Nat.sub_mul,
        Nat.mul_sub]
      have := Nat.mul_le_mul_right b le
      have := Nat.mul_le_mul_left y hab
      omega
    rw [eqn] at h
    exact Nat.le_trans h (Nat.mul_le_mul_right _ ih)

/-- Enumerate by the color of vertex zero and the coloring of its successors. -/
def colorings (K : Nat) : (n : Nat) → List (Fin n → Fin K)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange K).flatMap (fun c => (colorings K n).map (Fin.cases c))

private theorem length_flatMap_fixed (xs : List α) (f : α → List β)
    (h : ∀ x, (f x).length = m) : (xs.flatMap f).length = xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,h,Nat.succ_mul,Nat.add_comm]

theorem colorings_length (K n : Nat) : (colorings K n).length = K^n := by
  induction n with
  | zero => simp [colorings]
  | succ n ih =>
    rw [colorings, length_flatMap_fixed _ _ (m := K^n) (by simp [ih])]
    simp [Nat.pow_succ,Nat.mul_comm]

theorem mem_colorings (c : Fin n → Fin K) : c ∈ colorings K n := by
  induction n with
  | zero =>
    have h : c = Fin.elim0 := funext (fun v => Fin.elim0 v)
    simp [h,colorings]
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨c 0,List.mem_finRange _,List.mem_map.mpr ⟨_,ih (fun v => c v.succ),?_⟩⟩
    exact funext (Fin.cases rfl (fun _ => rfl))

theorem colorings_nodup (K n : Nat) : (colorings K n).Nodup := by
  induction n with
  | zero => simp [colorings]
  | succ n ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro c _
      apply List.Pairwise.map _ _ ih
      intro f g h eq
      exact h (funext (fun v => congrFun eq v.succ))
    · apply List.Pairwise.imp _ (List.nodup_finRange K)
      intro c d ne f hf f' hd eq
      subst f'
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
      obtain ⟨h,_,eq⟩ := List.mem_map.mp hd
      exact ne (congrFun eq 0).symm

theorem coloring_expectation_bound (events : List β) (bad : β → (Fin n → Fin K) → Bool)
    (h : badCount (colorings K n) events bad < K^n) :
    ∃ c, ∀ e ∈ events, bad e c = false := by
  rw [← colorings_length] at h
  obtain ⟨c,_,good⟩ := exists_good_coloring_of_bad_sum_lt _ _ _ h
  exact ⟨c,good⟩

/-- Weight of a single configuration in a coordinate list of length n. -/
def weight (n a b : Nat) (selected : List (Fin n)) :=
  a^selected.length * (b-a)^(n-selected.length)

def subsetLists : List α → List (List α)
  | [] => [[]]
  | v::vs => subsetLists vs ++ (subsetLists vs).map (v::·)

private theorem subsetLists_length {s : List α} (h : s ∈ subsetLists vs) : s.length ≤ vs.length := by
  induction vs generalizing s with
  | nil => simp [subsetLists] at h; simp [h]
  | cons v vs ih =>
    rcases List.mem_append.mp h with h|h
    · exact Nat.le_trans (ih h) (Nat.le_succ _)
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      exact Nat.succ_le_succ (ih hs)

def addList (s : VertexSet n) (xs : List (Fin n)) := fun v => xs.contains v || s v

private theorem sum_map_scale (xs : List α) (f : α → Nat) (k : Nat) :
    (xs.map (fun x => k*f x)).sum = k*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

theorem cubeSum_atoms (vs : List (Fin n)) (s : VertexSet n) (f : VertexSet n → Nat) :
    cubeSum a b f vs s = ((subsetLists vs).map (fun u =>
      a^u.length * (b-a)^(vs.length-u.length) * f (addList s u))).sum := by
  induction vs generalizing s with
  | nil =>
    have empty : addList s [] = s := by funext v; simp [addList]
    simp [subsetLists,cubeSum,empty]
  | cons v vs ih =>
    simp only [cubeSum,subsetLists,List.map_append,List.sum_append,List.map_map,ih]
    rw [← sum_map_scale,← sum_map_scale]
    congr 1
    · apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      have le := subsetLists_length hx
      rw [show (v::vs).length-x.length = (vs.length-x.length)+1 by simp; omega,Nat.pow_succ]
      ac_rfl
    · apply congrArg List.sum
      apply List.map_congr_left
      intro x _
      have add : addList (insertVertex v s) x = addList s (v::x) := by
        funext w
        by_cases h : w = v
        · simp [addList,insertVertex,h]
        · simp [addList,insertVertex,h,beq_eq_false_iff_ne.mpr h]
      simp [Nat.pow_succ,add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem familyWeight_atoms (F : Family n) (a b : Nat) :
    familyWeight F a b = ((subsetLists (List.finRange n)).map (fun u =>
      weight n a b u * (F (fun v => u.contains v)).toNat)).sum := by
  have zero (u : List (Fin n)) : addList (fun _ => false) u = fun v => u.contains v := by
    funext v; simp [addList]
  simpa [familyWeight,weight,zero] using cubeSum_atoms (a := a) (b := b) (List.finRange n)
    (fun _ => false) (fun s => (F s).toNat)

/-- Color coordinates in the given order. Colors outside the list keep their initial values. -/
def sampleColors (K : Nat) : List (Fin n) → (Fin n → Fin K) → List (Fin n → Fin K)
  | [], c => [c]
  | v::vs,c => (List.finRange K).flatMap (fun z =>
      sampleColors K vs (fun w => if w = v then z else c w))

theorem sampleColors_length (vs : List (Fin n)) (c : Fin n → Fin K) :
    (sampleColors K vs c).length = K^vs.length := by
  induction vs generalizing c with
  | nil => simp [sampleColors]
  | cons v vs ih =>
    rw [sampleColors,length_flatMap_fixed _ _ (m := K^vs.length) (fun _ => ih _)]
    simp [Nat.pow_succ,Nat.mul_comm]

private theorem countP_flatMap (xs : List α) (f : α → List β) (p : β → Bool) :
    (xs.flatMap f).countP p = (xs.map (fun x => (f x).countP p)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem sum_two_values (xs : List α) (p : α → Bool) (A B : Nat) :
    (xs.map (fun x => if p x then B else A)).sum = (xs.length-xs.countP p)*A + xs.countP p*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have le : xs.countP p ≤ xs.length := List.countP_le_length
    have eqn : xs.length+1-xs.countP p = (xs.length-xs.countP p)+1 := by omega
    cases h : p x <;> simp [h,ih,eqn,Nat.succ_mul] <;> omega

/-- The inverse image of a palette of r colors under independent uniform K-coloring
has exactly the Bernoulli r/K law, including for nonmonotone events. -/
theorem palette_count (F : Family n) (P : Fin K → Bool) (c : Fin n → Fin K) :
    let r := (List.finRange K).countP P
    (sampleColors K (List.finRange n) c).countP (fun g => F (fun w => P (g w))) =
      familyWeight F r K := by
  let r := (List.finRange K).countP P
  suffices ∀ (vs : List (Fin n)), vs.Nodup → ∀ (s : VertexSet n) (c : Fin n → Fin K),
      (∀ w ∈ vs, s w = false) → (∀ w, w ∉ vs → s w = P (c w)) →
      (sampleColors K vs c).countP (fun g => F (fun w => P (g w))) =
        cubeSum r K (fun x => (F x).toNat) vs s by
    exact this _ (List.nodup_finRange _) _ c (by simp) (by simp)
  intro vs
  induction vs with
  | nil =>
    intro _ s c _ same
    have eq : s = fun w => P (c w) := funext (fun w => same w (by simp))
    simp [sampleColors,cubeSum,eq]
    cases F (fun w => P (c w)) <;> rfl
  | cons v vs ih =>
    intro nd s c fresh same
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have ne (w) (hw : w ∈ vs) : w ≠ v := fun eq => out (eq ▸ hw)
    have single (z : Fin K) :
        (sampleColors K vs (fun w => if w = v then z else c w)).countP (fun g => F (fun w => P (g w))) =
          (if P z then cubeSum r K (fun x => (F x).toNat) vs (insertVertex v s)
           else cubeSum r K (fun x => (F x).toNat) vs s) := by
      cases hz : P z
      · simp only [Bool.false_eq_true,ite_false]
        apply ih nd _ _ (fun w hw => fresh w (List.mem_cons_of_mem _ hw))
        intro w hw
        by_cases h : w = v
        · simp [h,hz,fresh v (List.mem_cons_self ..)]
        · simp [h,same w (by simp [h,hw])]
      · simp only [ite_true]
        apply ih nd
        · intro w hw; simp [insertVertex,beq_eq_false_iff_ne.mpr (ne w hw),fresh w (List.mem_cons_of_mem _ hw)]
        · intro w hw
          by_cases h : w = v
          · simp [h,hz,insertVertex]
          · simp [h,insertVertex,beq_eq_false_iff_ne.mpr h,same w (by simp [h,hw])]
    rw [sampleColors,countP_flatMap]
    simp only [single,sum_two_values,List.length_finRange,cubeSum,r]

/-- Pascal recurrence for the number of palettes of a prescribed size. -/
def paletteChoose : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => paletteChoose n (k+1) + paletteChoose n k

def palettes : List α → Nat → List (List α)
  | _,0 => [[]]
  | [],_+1 => []
  | v::vs,k+1 => palettes vs (k+1) ++ (palettes vs k).map (v::·)

theorem palettes_length (xs : List α) (k : Nat) : (palettes xs k).length = paletteChoose xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih => cases k <;> simp [palettes,paletteChoose,ih]

theorem palette_members (h : P ∈ palettes xs k) : P.Sublist xs ∧ P.length = k := by
  induction xs generalizing P k with
  | nil => cases k <;> simp_all [palettes]
  | cons v vs ih =>
    cases k with
    | zero => simp_all [palettes]
    | succ k =>
      rcases List.mem_append.mp h with h|h
      · obtain ⟨sub,len⟩ := ih h
        exact ⟨sub.cons v,len⟩
      · obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp h
        obtain ⟨sub,len⟩ := ih hQ
        exact ⟨sub.cons_cons v,by simp [len]⟩

theorem extend_palette (xs : List α) (p : α → Bool) (k : Nat) (lo : xs.countP p ≤ k) (hi : k ≤ xs.length) :
    ∃ P ∈ palettes xs k, ∀ v ∈ xs, p v = true → v ∈ P := by
  induction xs generalizing k with
  | nil => have : k = 0 := by simpa using hi
           simp [this,palettes]
  | cons v vs ih =>
    cases k with
    | zero =>
      have all := List.countP_eq_zero.mp (Nat.eq_zero_of_le_zero lo)
      exact ⟨[],by simp [palettes],fun w hw hp => False.elim ((all _ hw) hp)⟩
    | succ k =>
      by_cases take : p v = true ∨ k = vs.length
      · have bound : vs.countP p ≤ k := by
          rcases take with hv|eq
          · simpa [List.countP_cons,hv] using lo
          · exact eq ▸ List.countP_le_length
        obtain ⟨Q,mem,cov⟩ := ih k bound (by simpa using hi)
        refine ⟨v::Q,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨Q,mem,rfl⟩)),?_⟩
        intro w hw hp
        rcases List.mem_cons.mp hw with eq|hw
        · simp [eq]
        · exact List.mem_cons_of_mem _ (cov w hw hp)
      · have hv : p v ≠ true := fun h => take (.inl h)
        have hk : k ≠ vs.length := fun h => take (.inr h)
        obtain ⟨Q,mem,cov⟩ := ih (k+1) (by simpa [List.countP_cons,hv] using lo) (by simp at hi;omega)
        refine ⟨Q,List.mem_append.mpr (.inl mem),?_⟩
        intro w hw hp
        rcases List.mem_cons.mp hw with eq|hw
        · exact False.elim (hv (eq ▸ hp))
        · exact cov w hw hp

theorem cubeSum_add (vs : List (Fin n)) (f g : VertexSet n → Nat) (s) :
    cubeSum a b f vs s + cubeSum a b g vs s = cubeSum a b (fun x => f x + g x) vs s := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    simp only [cubeSum,← ih,Nat.mul_add]
    omega

theorem cubeSum_congr_at (vs : List (Fin n)) (s : VertexSet n) {P : VertexSet n → Prop}
    (hs : P s) (ins : ∀ v ∈ vs, ∀ x, P x → P (insertVertex v x))
    (f g : VertexSet n → Nat) (eqn : ∀ x, P x → f x = g x) :
    cubeSum a b f vs s = cubeSum a b g vs s := by
  induction vs generalizing s with
  | nil => exact eqn _ hs
  | cons v vs ih =>
    have tail := fun w hw => ins w (List.mem_cons_of_mem v hw)
    simp only [cubeSum,ih _ hs tail,ih _ (ins _ (List.mem_cons_self ..) _ hs) tail]

theorem paletteChoose_step (m k : Nat) :
    paletteChoose (m+1) (k+1)*(k+1) = (m+1)*paletteChoose m k := by
  induction m generalizing k with
  | zero => cases k <;> simp [paletteChoose]
  | succ m ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp [paletteChoose] at h ⊢
      omega
    | succ k =>
      have h := ih (k+1)
      have h' := ih k
      change (paletteChoose (m+1) (k+2)+paletteChoose (m+1) (k+1))*(k+2) = _
      have pascal : paletteChoose (m+1) (k+1) = paletteChoose m (k+1)+paletteChoose m k := rfl
      grind

theorem paletteChoose_three (n : Nat) :
    paletteChoose (n+3) 3 * 6 = (n+3)*(n+2)*(n+1) := by
  have a := paletteChoose_step (n+2) 2
  have b := paletteChoose_step (n+1) 1
  have c := paletteChoose_step n 0
  change paletteChoose (n+3) 3*3 = _ at a
  change paletteChoose (n+2) 2*2 = _ at b
  rw [show paletteChoose n 0 = 1 by simp [paletteChoose]] at c
  change paletteChoose (n+1) 1*1 = (n+1)*1 at c
  grind

theorem paletteChoose_91_3 : paletteChoose 91 3 = 121485 := by
  have h := paletteChoose_three 88
  change paletteChoose 91 3*6 = 728910 at h
  omega

end HypergraphColoring
