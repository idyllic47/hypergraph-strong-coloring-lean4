import HypergraphColoring.Core

namespace HypergraphColoring

private def cell [DecidableEq σ] (xs : List α) (key : α → σ) (s : σ) :=
  xs.filter (fun x => key x = s)

private def ordinal [DecidableEq α] [DecidableEq σ] (xs : List α) (key : α → σ) (x : α) :=
  (cell xs key (key x)).idxOf x

private theorem cell_match [DecidableEq α] [DecidableEq β] [DecidableEq σ]
    (a : List α) (b : List β) (sa : α → σ) (sb : β → σ) (db : b.Nodup)
    (counts : ∀ s, (cell a sa s).length = (cell b sb s).length) (x : {v // v ∈ a}) :
    ∃ y : {v // v ∈ b}, sb y.val = sa x.val ∧ ordinal b sb y.val = ordinal a sa x.val := by
  let i := ordinal a sa x.val
  let s := sa x.val
  have hm : x.val ∈ cell a sa s := by simp [cell,s,x.property]
  have lt : i < (cell b sb s).length := Nat.lt_of_lt_of_eq (List.idxOf_lt_length_of_mem hm) (counts s)
  let y := (cell b sb s)[i]
  have hy : y ∈ cell b sb s := List.getElem_mem lt
  obtain ⟨yb,sy⟩ : y ∈ b ∧ sb y = s := by simpa [cell] using hy
  refine ⟨⟨y,yb⟩,sy,?_⟩
  change (cell b sb (sb y)).idxOf y = i
  rw [sy]
  exact List.Nodup.idxOf_getElem (db.filter _) i lt

private theorem ordinal_inj [DecidableEq α] [DecidableEq σ] (xs : List α) (s : α → σ)
    (x y : {v // v ∈ xs}) (key : s x.val = s y.val)
    (idx : ordinal xs s x.val = ordinal xs s y.val) : x = y := by
  unfold ordinal at idx
  rw [key] at idx
  have hx : x.val ∈ cell xs s (s y.val) := by simp [cell,x.property,key]
  have hy : y.val ∈ cell xs s (s y.val) := by simp [cell,y.property]
  have lx := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  have ly := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
  apply Subtype.ext
  grind

/-- Equal cell sizes give inverse maps preserving the entire membership signature. -/
theorem cell_bijection_of_same_signature {α β σ : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq σ] (a : List α) (b : List β) (da : a.Nodup) (db : b.Nodup)
    (sa : α → σ) (sb : β → σ)
    (counts : ∀ s, (a.filter (fun x => sa x = s)).length =
                   (b.filter (fun y => sb y = s)).length) :
    ∃ f : {x // x ∈ a} → {y // y ∈ b}, ∃ g : {y // y ∈ b} → {x // x ∈ a},
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧ ∀ x, sb (f x).val = sa x.val := by
  let f x := (cell_match a b sa sb db counts x).choose
  let g y := (cell_match b a sb sa da (fun s => (counts s).symm) y).choose
  have fs x := (cell_match a b sa sb db counts x).choose_spec
  have gs y := (cell_match b a sb sa da (fun s => (counts s).symm) y).choose_spec
  exact ⟨f,g,fun x => ordinal_inj a sa _ _ ((gs (f x)).1.trans (fs x).1)
    ((gs (f x)).2.trans (fs x).2),fun y => ordinal_inj b sb _ _ ((fs (g y)).1.trans (gs y).1)
    ((fs (g y)).2.trans (gs y).2),fun x => (fs x).1⟩

private theorem cover3 (p : List (Fin 7)) (h : p.length ≤ 3) :
    ∃ a b c : Fin 7, p ⊆ [a,b,c] := by
  cases p with
  | nil => exact ⟨0,0,0,by simp⟩
  | cons a p =>
    cases p with
    | nil => exact ⟨a,a,a,by simp⟩
    | cons b p =>
      cases p with
      | nil => exact ⟨a,b,b,by simp⟩
      | cons c p =>
        have eqn : p = [] := by simpa using h
        subst p; exact ⟨a,b,c,List.Subset.refl _⟩

private def balanced23 (i : Fin 23) : Fin 7 := ⟨i.val % 7,Nat.mod_lt _ (by decide)⟩

private theorem balanced23_capacity : ∀ a b c : Fin 7,
    ((List.finRange 23).filter (fun i => balanced23 i ∈ [a,b,c])).length ≤ 11 := by decide +kernel

/-- The balanced root when every edge has at least twelve vertices. -/
private theorem seven_of_minimum_twelve (H : Hypergraph n) (hn : n ≤ 23)
    (minimum : ∀ e, H.edge e → 12 ≤ e.length) :
    ∃ c : Fin n → Fin 7, IsCStrongColoring H 4 c := by
  let slot (v : Fin n) : Fin 23 := v.castLE hn
  refine ⟨fun v => balanced23 (slot v),?_⟩
  intro e he p cover
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,b,c,sub⟩ := cover3 p (by omega)
  let pool := (List.finRange 23).filter (fun i => balanced23 i ∈ [a,b,c])
  have inc : e.map slot ⊆ pool := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (sub (cover (List.mem_map.mpr ⟨v,hv,rfl⟩)))⟩
  have nd : (e.map slot).Nodup := List.pairwise_map.mpr ((H.nodup he).imp (fun ne eq => ne (Fin.ext (congrArg (Fin.val (n := 23)) eq))))
  have len := nd.length_le_of_subset inc
  have cap : pool.length ≤ 11 := balanced23_capacity a b c
  simp only [List.length_map] at len
  have := minimum e he
  omega

private def selections {α} (l : List α) (k : Nat) : List (List α) :=
  match l,k with
  | _,0 => [[]]
  | [],_+1 => []
  | x::xs,k+1 => if xs.length < k then [] else
      (selections xs k).map (x::·) ++ selections xs (k+1)

private theorem filter_selected {α} (l : List α) (p : α → Bool) :
    l.filter p ∈ selections l (l.filter p).length := by
  induction l with
  | nil => simp [selections]
  | cons x xs ih =>
    have le := List.length_filter_le p xs
    by_cases h : p x
    · simp [h,selections,Nat.not_lt.mpr le,ih]
    · simp only [List.filter_cons,h,Bool.false_eq_true,ite_false]
      generalize eq : (xs.filter p).length = k at ih le ⊢
      cases k with
      | zero => have nil : xs.filter p = [] := List.length_eq_zero_iff.mp eq
                simp [nil,selections]
      | succ k => simp [selections,show ¬xs.length < k by omega,ih]

private def palettes := (selections (List.finRange 7) 3)
private theorem palette_exists : ∀ a b c : Fin 7, ∃ p ∈ palettes, a ∈ p ∧ b ∈ p ∧ c ∈ p := by
  intro a b c
  have test : ∀ a b c : Fin 7, palettes.any (fun p => a ∈ p && b ∈ p && c ∈ p) := by decide +kernel
  simpa [Bool.and_assoc] using test a b c

private def label (w : List (Fin 7)) (i : Nat) := w[i]?.getD 6
private def pool (w : List (Fin 7)) (p : List (Fin 7)) :=
  (List.range w.length).filter (fun i => label w i ∈ p)

private abbrev Key := Nat × Nat
private def pairKey (a b : List α) [DecidableEq α] : Key := ((trace a b).length,max a.length b.length)

private structure Counter (H : Hypergraph n) (m rank : Nat) : Prop where
  inter : IsTIntersecting H 3
  anti : ∀ e, H.edge e → ∀ f, H.edge f → e ⊆ f → f ⊆ e
  minimum : ∀ e, H.edge e → m ≤ e.length
  upper : ∀ e, H.edge e → e.length ≤ rank
  bad : ∀ c : Fin n → Fin 7, ¬ IsCStrongColoring H 4 c

private def Avoid (H : Hypergraph n) (m : Nat) (known : List Key) :=
  ∀ e, H.edge e → ∀ f, H.edge f → min e.length f.length = m → pairKey e f ∉ known

private def Placed (H : Hypergraph n) (j : Fin n → Nat) (a : List Nat) :=
  ∃ e, H.edge e ∧ (e.map j).Perm a

private theorem subset_reverse {a b : List α} (da : a.Nodup) (ab : a ⊆ b) (le : b.length ≤ a.length) : b ⊆ a := by
  intro v vb; apply Classical.byContradiction; intro va
  have := (List.nodup_cons.mpr ⟨va,da⟩).length_le_of_subset (List.cons_subset.mpr ⟨vb,ab⟩)
  simp at this; omega

private theorem trace_perm [DecidableEq α] [DecidableEq β] (j : α → β)
    (inj : ∀ {a b}, j a = j b → a = b) {e f : List α} {s a : List β}
    (p : (e.map j).Perm s) (q : (f.map j).Perm a) :
    ((trace e f).map j).Perm (trace s a) := by
  have iffMem (v) : j v ∈ a ↔ v ∈ f := by
    rw [← q.mem_iff]; constructor
    · intro hv; obtain ⟨w,hw,eq⟩ := List.mem_map.mp hv; exact inj eq ▸ hw
    · intro hv; exact List.mem_map.mpr ⟨v,hv,rfl⟩
  have eqn : (trace e f).map j = trace (e.map j) a := by
    clear p
    induction e with
    | nil => rfl
    | cons v e ih =>
      by_cases hv : v ∈ f <;> simp [trace,hv,iffMem] at * <;> assumption
  exact eqn ▸ p.filter _

private def possible (m rank : Nat) (known : List Key) (anchors : List (List Nat)) (s : List Nat) : Bool :=
  m ≤ s.length && s.length ≤ rank && anchors.all (fun a =>
    let r := (trace s a).length
    3 ≤ r && (r < min s.length a.length || s.length == a.length) &&
    !(min s.length a.length == m && (r,max s.length a.length) ∈ known))

private theorem possible_of_placed (C : Counter H m rank) (av : Avoid H m known)
    (inj : ∀ {x y}, j x = j y → x = y)
    (ha : ∀ a ∈ anchors, Placed H j a) (hs : Placed H j s) : possible m rank known anchors s := by
  obtain ⟨e,he,ep⟩ := hs
  have le : e.length = s.length := by simpa using ep.length_eq
  simp only [possible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨le ▸ C.minimum e he,le ▸ C.upper e he⟩,?_⟩
  intro a hm
  obtain ⟨f,hf,fp⟩ := ha a hm
  have lf : f.length = a.length := by simpa using fp.length_eq
  have eqr : (trace e f).length = (trace s a).length := by simpa using (trace_perm j inj ep fp).length_eq
  have small : (trace e f).length < min e.length f.length ∨ e.length = f.length := by
    let z := trace e f
    have de : z.Nodup := (H.nodup he).filter _
    have se : z ⊆ e := fun _ hv => (List.mem_filter.mp hv).1
    have sf : z ⊆ f := fun _ hv => of_decide_eq_true (List.mem_filter.mp hv).2
    by_cases lt : z.length < min e.length f.length
    · exact Or.inl lt
    have eq (ab : e ⊆ f) : e.length = f.length := Nat.le_antisymm
      ((H.nodup he).length_le_of_subset ab) ((H.nodup hf).length_le_of_subset (C.anti e he f hf ab))
    apply Or.inr
    by_cases order : e.length ≤ f.length
    · exact eq (List.Subset.trans (subset_reverse de se (by omega)) sf)
    · exact eq (C.anti f hf e he (List.Subset.trans (subset_reverse de sf (by omega)) se))
  have sep := C.inter e he f hf
  have prev := av e he f hf
  simp only [pairKey,le,lf,eqr] at sep small prev
  by_cases eq : min s.length a.length = m
  · simpa [eq,prev eq,sep] using (show (trace s a).length < m ∨ s.length = a.length by simpa [eq] using small)
  · simp [eq,sep,small]

private structure Node where
  word : List (Fin 7)
  children : List (List Nat × Node)
  deriving Inhabited

private def rowOK (m rank : Nat) (finite : Bool) (known : List Key) (anchors : List (List Nat))
    (word : List (Fin 7)) (children : List (List Nat)) : Bool :=
  palettes.all fun p =>
    let slots := pool word p
    anchors.all (fun a => !a.all (fun i => label word i ∈ p)) &&
    (anchors.any (fun a => (trace a slots).length < 3) ||
      ((finite || !(6 ∈ p)) &&
      (List.range (slots.length+1)).all (fun k => k < m || rank < k ||
        (selections slots k).all (fun s => !possible m rank known anchors s || s ∈ children))))

private theorem bad_palette {H : Hypergraph n} (C : Counter H m rank) (c : Fin n → Fin 7) :
    ∃ e, H.edge e ∧ ∃ p ∈ palettes, ∀ v ∈ e, c v ∈ p := by
  have bad := C.bad c
  unfold IsCStrongColoring at bad
  simp only [Classical.not_forall] at bad
  obtain ⟨e,he,p,cov,small⟩ := bad
  obtain ⟨a,b,d,sub⟩ := cover3 p (by omega)
  obtain ⟨q,hq,qa,qb,qd⟩ := palette_exists a b d
  refine ⟨e,he,q,hq,?_⟩
  intro v hv
  have := sub (cov (List.mem_map.mpr ⟨v,hv,rfl⟩))
  simp at this; grind

private theorem replay_step {H : Hypergraph n} (C : Counter H m rank) (av : Avoid H m known)
    (j : Fin n → Nat) (inj : ∀ {v w}, j v = j w → v = w)
    (placed : ∀ a ∈ anchors, Placed H j a)
    (bounded : finite = true → ∀ v, j v < word.length)
    (anchorBound : ∀ a ∈ anchors, ∀ i ∈ a, i < word.length)
    (ok : rowOK m rank finite known anchors word children)
    (closed : ∀ s ∈ children, Placed H j s → False) : False := by
  obtain ⟨e,he,p,hp,cov⟩ := bad_palette C (fun v => label word (j v))
  let slots := pool word p
  have rule := (List.all_eq_true.mp ok p hp)
  simp only [Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at rule
  rcases rule.2 with ⟨a,ha,thin⟩|⟨outside,checks⟩
  · obtain ⟨f,hf,fp⟩ := placed a ha
    have d : ((trace e f).map j).Nodup := List.pairwise_map.mpr (((H.nodup he).filter _).imp (fun ne eq => ne (inj eq)))
    have inc : (trace e f).map j ⊆ trace a slots := by
      intro i hi; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
      obtain ⟨ve,vf'⟩ := List.mem_filter.mp hv
      have va := fp.mem_iff.mp (List.mem_map.mpr ⟨v,of_decide_eq_true vf',rfl⟩)
      simp [trace,slots,pool,va,anchorBound a ha _ va,cov v ve]
    have le := d.length_le_of_subset inc
    simp only [List.length_map] at le
    exact (Nat.not_lt_of_ge (Nat.le_trans (C.inter e he f hf) le)) thin
  · have inc : e.map j ⊆ slots := by
      intro i hi; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
      have col := cov v hv
      have lt : j v < word.length := by
        rcases outside with f|out
        · exact bounded f v
        · apply Classical.byContradiction; intro neg
          simp [label,List.getElem?_eq_none (by omega : word.length ≤ j v)] at col
          simp [col] at out
      simp [slots,pool,lt,col]
    let s := slots.filter (· ∈ e.map j)
    have ds : s.Nodup := ((List.nodup_range).filter _).filter _
    have ep : (e.map j).Perm s := (List.perm_ext_iff_of_nodup
      (List.pairwise_map.mpr ((H.nodup he).imp (fun ne eq => ne (inj eq)))) ds).mpr (by
        intro i; simp only [s,List.mem_filter,decide_eq_true_eq]; exact ⟨fun hi => ⟨inc hi,hi⟩,And.right⟩)
    have hs : Placed H j s := ⟨e,he,ep⟩
    have ps := possible_of_placed C av inj placed hs
    have le : s.length ≤ slots.length := List.length_filter_le _ _
    have eql : e.length = s.length := by simpa using ep.length_eq
    have lo := C.minimum e he
    have hi := C.upper e he
    have test := List.all_eq_true.mp checks s.length (List.mem_range.mpr (by change s.length < slots.length+1; omega))
    have valid : (selections slots s.length).all (fun s => !possible m rank known anchors s || s ∈ children) := by
      simpa [show ¬s.length < m by omega,show ¬rank < s.length by omega] using test
    have := List.all_eq_true.mp valid s (filter_selected slots (fun i => decide (i ∈ e.map j)))
    exact closed s (by simpa [ps] using this) hs

private theorem mapped_block [DecidableEq α] (a b c : List α) (nd : (a ++ (b ++ c)).Nodup) :
    b.map ((a ++ (b ++ c)).idxOf ·) = List.range' a.length b.length := by
  have cross := (List.pairwise_append.mp nd).2.2
  have db := (List.pairwise_append.mp (List.pairwise_append.mp nd).2.1).1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have lt : i < b.length := by simpa using hi
    have hm := List.getElem_mem lt
    have neg : b[i] ∉ a := fun ha => cross _ ha _ (List.mem_append_left _ hm) rfl
    simp [List.idxOf_append,neg,hm,List.Nodup.idxOf_getElem db i lt,Nat.add_comm]

private theorem eq_perm {a b : List α} (da : a.Nodup) (db : b.Nodup)
    (iffMem : ∀ v, v ∈ a ↔ v ∈ b) : a.Perm b :=
  (List.perm_ext_iff_of_nodup da db).mpr iffMem

private theorem canonical_pair {e f : List (Fin n)} (de : e.Nodup) (df : f.Nodup) :
    let r := (trace e f).length
    ∃ j : Fin n → Nat, (∀ {v w}, j v = j w → v = w) ∧ (∀ v, j v < n) ∧
      (e.map j).Perm (List.range e.length) ∧
      (f.map j).Perm (List.range r ++ List.range' e.length (f.length-r)) := by
  let both := trace e f
  let left := residual f e
  let right := residual e f
  let rest := (List.finRange n).filter (fun v => v ∉ e && v ∉ f)
  let order := both ++ (left ++ (right ++ rest))
  have bm {v} : v ∈ both ↔ v ∈ e ∧ v ∈ f := by simp [both,trace]
  have lm {v} : v ∈ left ↔ v ∈ e ∧ v ∉ f := by simp [left,residual]
  have rm {v} : v ∈ right ↔ v ∈ f ∧ v ∉ e := by simp [right,residual]
  have om {v} : v ∈ rest ↔ v ∉ e ∧ v ∉ f := by simp [rest]
  have dl : left.Nodup := de.filter _
  have dr : right.Nodup := df.filter _
  have db : both.Nodup := de.filter _
  have du : rest.Nodup := (List.nodup_finRange n).filter _
  have nd : order.Nodup := by
    simp only [order,List.nodup_append,db,dl,dr,du,true_and,List.mem_append,bm,lm,rm,om]
    grind
  have ndl : (both ++ left).Nodup := by simp [List.nodup_append,db,dl,bm,lm]; grind
  have ndr : (both ++ right).Nodup := by simp [List.nodup_append,db,dr,bm,rm]; grind
  have ep := eq_perm de ndl (by intro v; simp [bm,lm]; grind)
  have fp := eq_perm df ndr (by intro v; simp [bm,rm]; grind)
  have all v : v ∈ order := by simp [order,bm,lm,rm,om]; grind
  have size : order.length ≤ n := by
    simpa using nd.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  let j := fun v => order.idxOf v
  have mb : both.map j = List.range both.length := by
    simpa [j,order,List.range_eq_range'] using mapped_block [] both (left ++ (right ++ rest)) (by simpa using nd)
  have ml : left.map j = List.range' both.length left.length := mapped_block both left (right ++ rest) nd
  have mr : right.map j = List.range' (both.length + left.length) right.length := by
    simpa [j,order,List.append_assoc] using mapped_block (both ++ left) right rest (by simpa [order,List.append_assoc] using nd)
  have el := ep.length_eq
  have fl := fp.length_eq
  simp only [List.length_append] at el fl
  refine ⟨j,?_,fun v => Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (all v)) size,?_,?_⟩
  · intro v w eq
    have := List.getElem_idxOf (List.idxOf_lt_length_of_mem (all v))
    have := List.getElem_idxOf (List.idxOf_lt_length_of_mem (all w))
    dsimp [j] at eq
    grind
  · have := ep.map j
    rw [el,List.range_add]
    simpa only [List.map_append,mb,ml,List.range'_eq_map_range] using this
  · have := fp.map j
    simpa [mb,mr,←el,show f.length-both.length = right.length by omega,both] using this

private theorem trace_swap {a b : List (Fin n)} (da : a.Nodup) (db : b.Nodup) :
    (trace a b).length = (trace b a).length := by
  apply List.Perm.length_eq
  apply eq_perm (da.filter _) (db.filter _)
  intro x; simp [and_comm]

private def checkTree (m rank : Nat) (finite : Bool) (known : List Key)
    (anchors : List (List Nat)) (root : Node) : Bool :=
  (anchors.all (fun a => a.all (· < root.word.length))) &&
  rowOK m rank (finite && 23 ≤ root.word.length) known anchors root.word (root.children.map Prod.fst) &&
  root.children.attach.all (fun child => checkTree m rank finite known (child.val.1 :: anchors) child.val.2)
termination_by sizeOf root
decreasing_by
  cases root with
  | mk w children =>
    have hmem : sizeOf child.val < sizeOf children := List.sizeOf_lt_of_mem child.property
    have h : sizeOf child.val.2 < sizeOf child.val := by cases child.val; simp +arith
    simp_wf; omega

private theorem anchor_tree_sound {H : Hypergraph n} (C : Counter H m rank) (av : Avoid H m known)
    (finite : Bool) (limit : finite = true → n ≤ 23)
    (j : Fin n → Nat) (inj : ∀ {v w}, j v = j w → v = w) (bound : ∀ v, j v < n)
    (anchors : List (List Nat)) (hs : ∀ a ∈ anchors, Placed H j a)
    (root : Node) (checked : checkTree m rank finite known anchors root) : False := by
  rw [checkTree] at checked
  simp only [Bool.and_eq_true,List.all_eq_true] at checked
  refine replay_step C av j inj hs ?_ ?_ checked.1.2 ?_
  · intro full v
    obtain ⟨flag,len⟩ := Bool.and_eq_true_iff.mp full
    exact Nat.lt_of_lt_of_le (bound v) (Nat.le_trans (limit flag) (of_decide_eq_true len))
  · intro a ha i hi
    exact of_decide_eq_true (checked.1.1 a ha i hi)
  · intro s hm ps
    obtain ⟨child,mem,eq⟩ := List.mem_map.mp hm
    subst s
    apply anchor_tree_sound C av finite limit j inj bound (child.1 :: anchors) _ child.2
      (checked.2 ⟨child,mem⟩ (List.mem_attach ..))
    intro a ha
    rcases List.mem_cons.mp ha with rfl|old
    · exact ps
    · exact hs _ old
termination_by sizeOf root
decreasing_by
  cases root with
  | mk w children =>
    have hmem : sizeOf child < sizeOf children := List.sizeOf_lt_of_mem mem
    have h : sizeOf child.2 < sizeOf child := by cases child; simp +arith
    simp_wf; omega

private structure PairRow where
  key : Key
  root : Node

private def pairSlots (m : Nat) (key : Key) :=
  [List.range m, List.range key.1 ++ List.range' m (key.2-key.1)]

private def rootOK (m rank : Nat) (finite : Bool) (known : List Key) (word : List (Fin 7)) : Bool :=
  (m ≤ word.length) && (!finite || 23 ≤ word.length) && palettes.all (fun p =>
    let slots := pool word p
    let a := List.range m
    let inside := (trace a slots).length
    let outside := if finite || !(6 ∈ p) then (slots.filter (· ∉ a)).length else rank
    (List.range (inside+1)).all (fun r => (List.range (rank+1)).all (fun k =>
      !(3 ≤ r && r ≤ k && m ≤ k && k ≤ r+outside && (r < m || k == m)) || (r,k) ∈ known)))

private theorem root_sound {H : Hypergraph n} (C : Counter H m rank) (av : Avoid H m known)
    (s : List (Fin n)) (hs : H.edge s) (sz : s.length = m)
    (finite : Bool) (limit : finite = true → n ≤ 23) (word)
    (ok : rootOK m rank finite known word) : False := by
  obtain ⟨j,inj,bound,ep,_⟩ := canonical_pair (H.nodup hs) (H.nodup hs)
  rw [sz] at ep
  obtain ⟨e,he,p,hp,cov⟩ := bad_palette C (fun v => label word (j v))
  let a := List.range m
  let slots := pool word p
  let r := (trace e s).length
  have placed {v} : j v ∈ a ↔ v ∈ s := by
    rw [← ep.mem_iff]
    constructor
    · intro h; obtain ⟨w,hw,eq⟩ := List.mem_map.mp h; exact inj eq ▸ hw
    · intro h; exact List.mem_map.mpr ⟨v,h,rfl⟩
  have rules := Bool.and_eq_true_iff.mp ok
  obtain ⟨len,full⟩ := Bool.and_eq_true_iff.mp rules.1
  have lengthOK : m ≤ word.length := of_decide_eq_true len
  have lo := C.inter e he s hs
  have rk : r ≤ e.length := List.length_filter_le _ _
  have mlo := C.minimum e he
  have hi := C.upper e he
  have edgeRange : r < m ∨ e.length = m := by
    by_cases lt : r < m
    · exact Or.inl lt
    have sub : trace e s ⊆ s := fun _ hv => of_decide_eq_true (List.mem_filter.mp hv).2
    have rev := subset_reverse ((H.nodup he).filter _) sub (show s.length ≤ r by omega)
    have inc : s ⊆ e := fun _ hv => (List.mem_filter.mp (rev hv)).1
    have := (H.nodup he).length_le_of_subset (C.anti s hs e he inc)
    exact Or.inr (by omega)
  have slotMem {v} (ve : v ∈ e) (lt : j v < word.length) : j v ∈ slots := by simp [slots,pool,lt,cov v ve]
  have rle : r ≤ (trace a slots).length := by
    have d : ((trace e s).map j).Nodup := List.pairwise_map.mpr (((H.nodup he).filter _).imp (fun ne eq => ne (inj eq)))
    rw [show r = ((trace e s).map j).length by simp [r]]
    apply d.length_le_of_subset
    intro i hx; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨ve,vs⟩ := List.mem_filter.mp hv
    have va := placed.mpr (of_decide_eq_true vs)
    exact List.mem_filter.mpr ⟨va,decide_eq_true (slotMem ve (Nat.lt_of_lt_of_le (List.mem_range.mp va) lengthOK))⟩
  let outside := if finite || !(6 ∈ p) then (slots.filter (· ∉ a)).length else rank
  have total : e.length ≤ r + outside := by
    dsimp only [outside]
    split
    next cond =>
      have inc : (residual s e).map j ⊆ slots.filter (· ∉ a) := by
        intro i hi; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
        obtain ⟨ve,vs⟩ : v ∈ e ∧ v ∉ s := by simpa [residual] using hv
        have lt : j v < word.length := by
          rcases Bool.or_eq_true_iff.mp cond with f|out
          · have span : 23 ≤ word.length := by simpa [f] using full
            exact Nat.lt_of_lt_of_le (bound v) (Nat.le_trans (limit f) span)
          · apply Classical.byContradiction; intro neg
            have col := cov v ve
            simp [label,List.getElem?_eq_none (by omega : word.length ≤ j v)] at col
            simp [col] at out
        simp [slotMem ve lt,placed,vs]
      have nd : ((residual s e).map j).Nodup := List.pairwise_map.mpr (((H.nodup he).filter _).imp (fun ne eq => ne (inj eq)))
      have le := nd.length_le_of_subset inc
      have covE : e ⊆ trace e s ++ residual s e := by
        intro v hv; by_cases vs : v ∈ s <;> simp [trace,residual,hv,vs]
      have size := (H.nodup he).length_le_of_subset covE
      simp only [List.length_append,List.length_map] at size le
      change e.length ≤ (trace e s).length + _
      omega
    next => omega
  have line := List.all_eq_true.mp rules.2 p hp
  have good := List.all_eq_true.mp (List.all_eq_true.mp line r (List.mem_range.mpr (Nat.lt_succ_of_le rle))) e.length
    (List.mem_range.mpr (by omega))
  have lower : 3 ≤ r := lo
  have key : (r,e.length) ∈ known := by
    change (!(decide (3 ≤ r) && decide (r ≤ e.length) && decide (m ≤ e.length) && decide (e.length ≤ r+outside) && (decide (r < m) || (e.length == m))) || decide ((r,e.length) ∈ known)) = true at good
    have side : (decide (r < m) || (e.length == m)) = true := by simpa using edgeRange
    simpa only [decide_eq_true lower,decide_eq_true rk,decide_eq_true mlo,decide_eq_true total,side,Bool.true_and,Bool.not_true,Bool.false_or,decide_eq_true_eq] using good
  have excl := av e he s hs (by omega)
  exact excl (by simpa [pairKey,sz,Nat.max_eq_left mlo,r] using key)

private def programOK (m rank : Nat) (finite : Bool) (word : List (Fin 7))
    (known : List Key) : List PairRow → Bool
  | [] => rootOK m rank finite known word
  | row::rows => checkTree m rank finite known (pairSlots m row.key) row.root &&
      programOK m rank finite word (row.key :: known) rows

private theorem program_sound {H : Hypergraph n} (C : Counter H m rank)
    (s : List (Fin n)) (hs : H.edge s) (sz : s.length = m)
    (finite : Bool) (limit : finite = true → n ≤ 23) (word known rows)
    (av : Avoid H m known) (ok : programOK m rank finite word known rows) : False := by
  induction rows generalizing known with
  | nil => exact root_sound C av s hs sz finite limit word ok
  | cons row rows ih =>
    obtain ⟨checked,next⟩ := Bool.and_eq_true_iff.mp ok
    have exclude (e f : List (Fin n)) (he : H.edge e) (hf : H.edge f) (em : e.length = m)
        (fl : f.length = row.key.2) (r : (trace e f).length = row.key.1) : False := by
      obtain ⟨j,inj,bound,ep,fp⟩ := canonical_pair (H.nodup he) (H.nodup hf)
      rw [em] at ep
      rw [r,em,fl] at fp
      apply anchor_tree_sound C av finite limit j inj bound (pairSlots m row.key) _ row.root checked
      intro a ha
      simp only [pairSlots,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      · exact ⟨e,he,ep⟩
      · exact ⟨f,hf,fp⟩
    apply ih _ _ next
    intro e he f hf mm bad
    rcases List.mem_cons.mp bad with eq|prev
    · have r := congrArg Prod.fst eq
      have k := congrArg Prod.snd eq
      change (trace e f).length = row.key.1 at r
      change max e.length f.length = row.key.2 at k
      by_cases le : e.length ≤ f.length
      · exact exclude e f he hf (by omega) (by omega) r
      · exact exclude f e hf he (by omega) (by omega) ((trace_swap (H.nodup hf) (H.nodup he)).trans r)
    · exact av e he f hf mm prev

private def readWord (s : String) : List (Fin 7) :=
  s.toList.map (fun c => ⟨(c.toNat - '0'.toNat) % 7,Nat.mod_lt _ (by decide)⟩)

/- Fixed rows from seven_certificate_replay.py. Each child is indexed by the exact
ascending slot list of its bad edge. Words for equivalent child configurations
are expanded under permutations within the parent membership cells. The checker
verifies every expanded word against its actual anchors. -/
private def pairs7 : List PairRow :=
  [⟨(3,7),⟨readWord "01201233445", []⟩⟩,
   ⟨(3,8),⟨readWord "012012334455", []⟩⟩,
   ⟨(4,7),⟨readWord "0123012445", []⟩⟩,
   ⟨(4,8),⟨readWord "01230124455", []⟩⟩,
   ⟨(3,9),⟨readWord "0120123344445", []⟩⟩,
   ⟨(4,9),⟨readWord "012344501235", []⟩⟩,
   ⟨(3,10),⟨readWord "01201233444454", []⟩⟩,
   ⟨(4,10),⟨readWord "0123445012355", []⟩⟩]

private theorem rankCheck7 : programOK 7 10 false (readWord "0123450") [] (pairs7) := by decide +kernel

private theorem finiteCheck7 : programOK 7 23 true (readWord "01230126546546546546546") [] (pairs7) := by decide +kernel

private def pairs8 : List PairRow :=
  [⟨(3,8),⟨readWord "0120123344555", []⟩⟩,
   ⟨(4,8),⟨readWord "012301234445", []⟩⟩,
   ⟨(3,9),⟨readWord "01201233444555", []⟩⟩,
   ⟨(4,9),⟨readWord "0123012344455", []⟩⟩,
   ⟨(3,10),⟨readWord "012012334445553", []⟩⟩,
   ⟨(4,10),⟨readWord "01230123444554", []⟩⟩]

private theorem rankCheck8 : programOK 8 10 false (readWord "01234501") [] (pairs8) := by decide +kernel

private theorem finiteCheck8 : programOK 8 23 true (readWord "01230123654654654654654") [] (pairs8) := by decide +kernel

private def pairs9 : List PairRow :=
  [⟨(4,9),⟨readWord "01230123445555", []⟩⟩,
   ⟨(5,9),⟨readWord "0123401235555", []⟩⟩,
   ⟨(5,10),⟨readWord "01234012355555", []⟩⟩,
   ⟨(3,9),⟨readWord "012012334345555", [
  ([6,7,8,9,10,11,12,13,14], ⟨readWord "333161210045542", []⟩)]⟩⟩,
   ⟨(4,10),⟨readWord "012301234455555", []⟩⟩,
   ⟨(3,10),⟨readWord "0120123343455555", [
  ([6,7,8,9,10,11,12,13,14,15], ⟨readWord "4024031310525554", []⟩)]⟩⟩]

private theorem rankCheck9 : programOK 9 10 false (readWord "012345012") [] (pairs9) := by decide +kernel

private def finiteCheck9Rows : List PairRow :=
  pairs9 ++ [
      ⟨(4,11),⟨readWord "35220404651531630124640", [
    ([0,4,5,6,7,12,15,16,19,21,22], ⟨readWord "12240550616641333400255", [
      ([0,4,5,6,7,9,13,18,19,21,22], ⟨readWord "50664322141130625634150", []⟩)]⟩),
    ([1,4,5,6,7,9,11,16,19,21,22], ⟨readWord "21240550641366133400255", [
      ([1,4,5,6,7,10,14,18,19,21,22], ⟨readWord "05664322134211065634150", []⟩)]⟩)]⟩⟩]

private theorem finiteCheck9 : programOK 9 23 true (readWord "01234012365656565656565") [] finiteCheck9Rows := by decide +kernel

private def pairs10 : List PairRow :=
  [⟨(5,10),⟨readWord "301254444405132", []⟩⟩,
   ⟨(4,10),⟨readWord "1235032501444404", [
  ([0,4,8,9,10,11,12,13,14,15], ⟨readWord "2011513455240343", []⟩),
  ([1,4,6,8,10,11,12,13,14,15], ⟨readWord "0211515354240343", []⟩),
  ([2,4,5,8,10,11,12,13,14,15], ⟨readWord "0121551354240343", []⟩),
  ([3,4,7,8,10,11,12,13,14,15], ⟨readWord "0112513554240343", []⟩)]⟩⟩]

private def rankCheck10Rows : List PairRow :=
  pairs10 ++ [
      ⟨(3,10),⟨readWord "15322222404413005", [
    ([3,4,5,6,7,8,9,10,11,14], ⟨readWord "44432203105103555", []⟩),
    ([3,4,5,6,7,8,9,10,11,15], ⟨readWord "44432203105103555", []⟩),
    ([3,4,5,6,7,8,9,10,14,15], ⟨readWord "44432203105035155", []⟩),
    ([3,4,5,6,7,8,9,11,14,15], ⟨readWord "44432203100535155", []⟩)]⟩⟩]

private theorem rankCheck10 : programOK 10 10 false (readWord "0123450123") [] rankCheck10Rows := by decide +kernel

private def finiteCheck10Rows : List PairRow :=
  pairs10 ++ [
      ⟨(3,10),⟨readWord "60514452132056362140341", [
    ([0,3,4,5,8,13,15,17,18,21,22], ⟨readWord "62152500164043345634213", []⟩)]⟩⟩,
      ⟨(4,11),⟨readWord "51364424006135225060134", [
    ([0,4,5,7,8,9,13,16,17,19], ⟨readWord "10351535264443006206214", []⟩),
    ([0,4,5,7,8,9,13,16,17,22], ⟨readWord "10351535264443006202146", []⟩),
    ([0,4,5,7,8,9,13,16,19,22], ⟨readWord "10351535264443006022146", []⟩),
    ([0,4,5,7,8,9,13,16,17,19,22], ⟨readWord "34562110052342365400611", [
      ([0,5,6,7,8,11,14,18,19,21,22], ⟨readWord "52501132036666044154432", []⟩)]⟩)]⟩⟩]

private theorem finiteCheck10 : programOK 10 23 true (readWord "01234012346565656565656") [] finiteCheck10Rows := by decide +kernel

private def pairs11 : List PairRow :=
  []

private def finiteCheck11Rows : List PairRow :=
  pairs11 ++ [
      ⟨(3,11),⟨readWord "25604650010112353364442", [
    ([3,4,7,8,10,14,16,17,19,20,21], ⟨readWord "41130115653442002562634", [
      ([0,1,2,3,5,6,10,11,12,21,22], ⟨readWord "16443304626105515225203", []⟩)]⟩)]⟩⟩]

private theorem finiteCheck11 : programOK 11 23 true (readWord "01230123012654654654654") [] finiteCheck11Rows := by decide +kernel

private theorem shortest {P : List α → Prop} (e : List α) (he : P e) :
    ∃ s, P s ∧ ∀ f, P f → s.length ≤ f.length := by
  suffices ∀ k e, e.length = k → P e → ∃ s, P s ∧ ∀ f, P f → s.length ≤ f.length by exact this _ e rfl he
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro e len he
    by_cases minimal : ∀ f, P f → e.length ≤ f.length
    · exact ⟨e,he,minimal⟩
    · simp only [Classical.not_forall] at minimal
      obtain ⟨f,hf,lt⟩ := minimal
      exact ih f.length (by omega) f rfl hf

private theorem reduce_to_counter (H : Hypergraph n) (h : IsTIntersecting H 3)
    (upper : ∀ e, H.edge e → e.length ≤ rank)
    (close : ∀ (K : Hypergraph n) (s : List (Fin n)), K.edge s → 7 ≤ s.length →
      Counter K s.length rank → False) : ∃ c : Fin n → Fin 7, IsCStrongColoring H 4 c := by
  classical
  by_cases small : ∃ s, H.edge s ∧ s.length ≤ 6
  · obtain ⟨s,hs,sz⟩ := small
    exact small_edge H h s hs sz
  let K : Hypergraph n := {
    edge := fun e => H.edge e ∧ ∀ f, H.edge f → f ⊆ e → e ⊆ f
    nodup := fun he => H.nodup he.1
    perm := fun p he => ⟨H.perm p he.1,fun f hf sub =>
      List.Subset.trans (fun _ hm => p.mem_iff.mpr hm) (he.2 f hf (fun _ hm => p.mem_iff.mpr (sub hm)))⟩ }
  have subedge (e) (he : H.edge e) : ∃ s, K.edge s ∧ s ⊆ e := by
    obtain ⟨s,⟨hs,sub⟩,best⟩ := shortest (P := fun s => H.edge s ∧ s ⊆ e) e ⟨he,List.Subset.refl _⟩
    exact ⟨s,⟨hs,fun f hf inc => subset_reverse (H.nodup hf) inc (best f ⟨hf,List.Subset.trans inc sub⟩)⟩,sub⟩
  suffices result : ∃ c : Fin n → Fin 7, IsCStrongColoring K 4 c by
    obtain ⟨c,hc⟩ := result
    refine ⟨c,?_⟩
    intro e he p cover
    obtain ⟨s,hs,inc⟩ := subedge e he
    have sz : ¬s.length ≤ 6 := fun le => small ⟨s,hs.1,le⟩
    have := hc s hs p (List.Subset.trans (List.map_subset c inc) cover)
    omega
  by_cases nonempty : ∃ s, K.edge s
  · obtain ⟨a,ha⟩ := nonempty
    obtain ⟨s,hs,minimal⟩ := shortest a ha
    apply Classical.byContradiction; intro bad
    apply close K s hs (by have ne : ¬s.length ≤ 6 := fun le => small ⟨s,hs.1,le⟩; omega)
    exact ⟨fun e he f hf => h e he.1 f hf.1,fun e he f hf inc => hf.2 e he.1 inc,
      minimal,fun e he => upper e he.1,fun c hc => bad ⟨c,hc⟩⟩
  · exact ⟨fun _ => 0,fun e he => False.elim (nonempty ⟨e,he⟩)⟩

theorem rank_at_most_ten (H : Hypergraph n) (h : IsTIntersecting H 3)
    (rank : ∀ e, H.edge e → e.length ≤ 10) :
    ∃ c : Fin n → Fin 7, IsCStrongColoring H 4 c := by
  apply reduce_to_counter H h rank
  intro K s hs lo C
  have hi := C.upper s hs
  generalize eq : s.length = m at C hi lo
  have close := program_sound C s hs eq false (by simp)
  have empty : Avoid K m [] := by intro _ _ _ _ _; simp
  rcases (show m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 by omega) with rfl|rfl|rfl|rfl <;>
    first | exact close _ _ _ empty rankCheck7 | exact close _ _ _ empty rankCheck8
          | exact close _ _ _ empty rankCheck9 | exact close _ _ _ empty rankCheck10

theorem short_subedges_ten (H : Hypergraph n) (h : IsTIntersecting H 3)
    (sub : ∀ e, H.edge e → ∃ s, H.edge s ∧ s ⊆ e ∧ s.length ≤ 10) :
    ∃ c : Fin n → Fin 7, IsCStrongColoring H 4 c := by
  classical
  by_cases small : ∃ s, H.edge s ∧ s.length ≤ 6
  · obtain ⟨s,hs,sz⟩ := small
    exact small_edge H h s hs sz
  let K : Hypergraph n := {
    edge := fun e => H.edge e ∧ e.length ≤ 10
    nodup := fun he => H.nodup he.1
    perm := fun p he => ⟨H.perm p he.1,p.length_eq ▸ he.2⟩ }
  obtain ⟨c,good⟩ := rank_at_most_ten K (fun e he f hf => h e he.1 f hf.1) (fun _ he => he.2)
  refine ⟨c,?_⟩
  intro e he p hp
  obtain ⟨s,hs,inc,sz⟩ := sub e he
  have ne : ¬s.length ≤ 6 := fun le => small ⟨s,hs,le⟩
  have := good s ⟨hs,sz⟩ p (List.Subset.trans (List.map_subset c inc) hp)
  omega

theorem at_most_twenty_three (H : Hypergraph n) (h : IsTIntersecting H 3) (hn : n ≤ 23) :
    ∃ c : Fin n → Fin 7, IsCStrongColoring H 4 c := by
  apply reduce_to_counter H h (rank := 23) (fun e he => Nat.le_trans (by
    simpa using (H.nodup he).length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)) hn)
  intro K s hs lo C
  by_cases large : 12 ≤ s.length
  · obtain ⟨c,hc⟩ := seven_of_minimum_twelve K hn (fun e he => Nat.le_trans large (C.minimum e he))
    exact C.bad c hc
  generalize eq : s.length = m at C large lo
  have close := program_sound C s hs eq true (fun _ => hn)
  have empty : Avoid K m [] := by intro _ _ _ _ _; simp
  rcases (show m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    first | exact close _ _ _ empty finiteCheck7 | exact close _ _ _ empty finiteCheck8
          | exact close _ _ _ empty finiteCheck9 | exact close _ _ _ empty finiteCheck10
          | exact close _ _ _ empty finiteCheck11

#print axioms cell_bijection_of_same_signature
#print axioms rank_at_most_ten
#print axioms short_subedges_ten
#print axioms at_most_twenty_three


end HypergraphColoring
