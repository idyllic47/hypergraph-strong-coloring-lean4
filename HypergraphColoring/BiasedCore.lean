import HypergraphColoring.Shifting

namespace HypergraphColoring

/-- Fix the bits on B to S. Coordinates of x on B are ignored. -/
def fillSection (B S x : VertexSet n) : VertexSet n := fun w =>
  if B w then S w else x w

def sectionFamily (F : Family n) (B S : VertexSet n) : Family n :=
  fun x => F (fillSection B S x)

theorem section_upset (F : Family n) (up : IsUpset F) (B S : VertexSet n) :
    IsUpset (sectionFamily F B S) := by
  intro x y h
  apply up
  intro w hw
  cases hb : B w <;> simp_all [fillSection,subsetOf]

theorem proper_section_crosses_full (F : Family n) (inter : FamilyTIntersecting F t)
    (B S : VertexSet n) (small : setCard S < t) :
    CrossIntersecting (sectionFamily F B S) (sectionFamily F B B) := by
  intro x y hx hy
  apply Classical.byContradiction
  intro disjoint
  have le := inter _ _ hx hy
  have upper : meetCard (fillSection B S x) (fillSection B B y) ≤ setCard S := by
    apply List.countP_mono_left
    intro w _ hw
    cases hb : B w <;> simp_all [fillSection]
    simp [disjoint w hw.1] at hw
  omega

/-- Mass of members meeting the private-color set in fewer than t vertices.
For the empty set and t positive, this is the entire family mass. -/
def missingWeight (F : Family n) (J : VertexSet n) (t a b : Nat) :=
  familyWeight (fun s => F s && decide (meetCard J s < t)) a b

/-- Exact rational comparisons used to undo shifts and count palettes at 91 colors.
N and M count triples from palettes of size 91 and 94. -/
theorem bootstrap_91_arithmetic :
    let p : Rat := 3/91
    let N : Rat := 91*90*89/6
    let M : Rat := 94*93*92/6
    let A := 1/(N*p^3)
    let B : Rat := 1239/10000
    let x : Rat := 47/1000
    let d : Rat := 1164/10000
    p ≤ (1-p)^101 ∧ B ≤ A - (1/(1-p)^3-1) ∧
    x ≤ (B-p)/(2*(1-p)) ∧ d ≤ B-(1-p)*(1-x)^101 ∧
    (1-d)^101 < (A-B)*p^3 ∧ (1-d)^101*M < 1 ∧
    3/88 ≤ (1-p)^100 ∧ (1-d)^100*N < 1 := by
  decide +kernel

/-- Union of all sections whose part on B has fewer than t vertices. -/
noncomputable def properSections (F : Family n) (B : VertexSet n) (t : Nat) : Family n := by
  classical
  exact fun x => decide (∃ S, setCard S < t ∧ sectionFamily F B S x = true)

theorem properSections_upset (F : Family n) (up : IsUpset F) (B : VertexSet n) (t : Nat) :
    IsUpset (properSections F B t) := by
  classical
  intro x y le hx
  obtain ⟨S,small,hs⟩ := of_decide_eq_true hx
  exact decide_eq_true ⟨S,small,section_upset F up B S x y le hs⟩

theorem properSections_cross_full (F : Family n) (hi : FamilyTIntersecting F t) (B : VertexSet n) :
    CrossIntersecting (sectionFamily F B B) (properSections F B t) := by
  classical
  intro x y hx hy
  obtain ⟨S,small,hs⟩ := of_decide_eq_true hy
  obtain ⟨w,wy,wx⟩ := proper_section_crosses_full F hi B S small y x hs hx
  exact ⟨w,wx,wy⟩

theorem properSections_product_bound (F : Family n) (hi : FamilyTIntersecting F t)
    (up : IsUpset F) (B : VertexSet n) {a b r q : Nat} (k : Nat)
    (hab : a ≤ b) (hb : 0 < b) (hr : r ≤ q) (hq : 0 < q) (bias : r*b^k ≤ (b-a)^k*q) :
    familyWeight (properSections F B t) r q * (b^n)^k ≤
      q^n * (b^n-familyWeight (sectionFamily F B B) a b)^k := by
  have comp := complement_coupling _ _ (properSections_cross_full F hi B) a b hab
  exact intersection_product_bound _ _ (properSections_upset F up B t) k hab hb hr hq bias (by omega)

theorem missingWeight_le_properSections (F : Family n) (B : VertexSet n) (t a b : Nat) :
    missingWeight F B t a b ≤ familyWeight (properSections F B t) a b := by
  classical
  apply cubeSum_mono
  intro x
  cases hf : F x <;> simp [hf]
  by_cases h : meetCard B x < t
  · let S : VertexSet n := fun w => B w && x w
    have same : fillSection B S x = x := by funext w; cases hb : B w <;> simp [fillSection,S,hb]
    have mem : properSections F B t x = true := decide_eq_true ⟨S,h,by simpa [sectionFamily,same] using hf⟩
    simp [mem,h]
  · simp [h]

def fullStar (F : Family n) (B : VertexSet n) : Family n :=
  fun x => F x && (List.finRange n).all (fun w => !B w || x w)

def swapSet (i j : Fin n) (s : VertexSet n) := setPair i j s (s j,s i)

private def containsCore (B x : VertexSet n) :=
  (List.finRange n).all (fun w => !B w || x w)

private theorem containsCore_iff : containsCore B x = true ↔ subsetOf B x := by
  simp [containsCore,subsetOf]
  grind

private def exchange (i j w : Fin n) := if w = i then j else if w = j then i else w

private theorem exchange_twice (i j w : Fin n) : exchange i j (exchange i j w) = w := by
  by_cases h : w = i <;> by_cases h' : w = j <;> simp_all [exchange] <;> grind

private theorem swap_apply (i j w : Fin n) (x : VertexSet n) : swapSet i j x w = x (exchange i j w) := by
  by_cases h : w = i <;> by_cases h' : w = j <;> simp [swapSet,setPair,exchange,h,h'] <;> grind

private theorem swap_contains (B x : VertexSet n) (i j : Fin n) :
    containsCore B (swapSet i j x) = containsCore (swapSet i j B) x := by
  apply Bool.eq_iff_iff.mpr
  rw [containsCore_iff,containsCore_iff]
  constructor <;> intro h w hw
  · rw [swap_apply] at hw
    simpa only [swap_apply,exchange_twice] using h (exchange i j w) hw
  · rw [swap_apply]
    apply h (exchange i j w)
    simpa only [swap_apply,exchange_twice] using hw

private theorem invariant_shift (F C : Family n) (i j : Fin n) (inv : ∀ x, C (swapSet i j x) = C x) :
    shiftFam (fun x => F x && C x) i j = fun x => shiftFam F i j x && C x := by
  funext x
  have self : setPair i j x (x i,x j) = x := by
    funext w; by_cases h : w = i <;> by_cases h' : w = j <;> simp_all [setPair]
  have other : C (setPair i j x (x j,x i)) = C x := inv x
  cases hl : x i <;> cases hr : x j <;> simp only [hl,hr] at self other <;>
    simp [shiftFam,pairAt,hl,hr,sortPair,self,other] <;> grind

/-- A shifted star pulls back into the union of its two possible original stars. -/
theorem unshift_star_bound (F : Family n) (B : VertexSet n) (i j : Fin n) (lt : i < j) (a b : Nat) :
    familyWeight (fullStar (shiftFam F i j) B) a b ≤
      familyWeight (fullStar F B) a b + familyWeight (fullStar F (swapSet i j B)) a b := by
  let C := fun x => containsCore B x || containsCore (swapSet i j B) x
  have twice : swapSet i j (swapSet i j B) = B := by funext w; simp only [swap_apply,exchange_twice]
  have inv (x) : C (swapSet i j x) = C x := by simp [C,swap_contains,twice,Bool.or_comm]
  have inc := cubeSum_mono (a := a) (b := b)
    (f := fun x => (fullStar (shiftFam F i j) B x).toNat)
    (g := fun x => (shiftFam F i j x && C x).toNat)
    (by intro x; change (_ && containsCore B x).toNat ≤ _
        cases shiftFam F i j x <;> cases hb : containsCore B x <;> simp [C,hb])
    (List.finRange n) (fun _ => false)
  change familyWeight _ a b ≤ familyWeight (fun x => shiftFam F i j x && C x) a b at inc
  rw [← invariant_shift F C i j inv,shift_preserves_weight _ i j lt a b] at inc
  apply Nat.le_trans inc
  unfold familyWeight
  rw [cubeSum_add]
  apply cubeSum_mono
  intro x
  change (F x && C x).toNat ≤ (F x && containsCore B x).toNat + (F x && containsCore (swapSet i j B) x).toNat
  cases hf : F x <;> cases h₁ : containsCore B x <;> cases h₂ : containsCore (swapSet i j B) x <;> simp [C,h₁,h₂]

private theorem cubeSum_scale (vs : List (Fin n)) (s : VertexSet n) (f : VertexSet n → Nat) (k) :
    k*cubeSum a b f vs s = cubeSum a b (fun x => k*f x) vs s := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    simp only [cubeSum,← ih,Nat.mul_add]
    ac_rfl

private theorem force_all (vs : List (Fin n)) (s : VertexSet n) (nd : vs.Nodup)
    (fresh : ∀ w ∈ vs, s w = false) (f : VertexSet n → Nat) (hab : a ≤ b) :
    cubeSum a b (fun x => (vs.all x).toNat*f x) vs s = a^vs.length*f (addList s vs) := by
  induction vs generalizing s with
  | nil =>
    have eqn : addList s [] = s := by funext w; simp [addList]
    simp [cubeSum,eqn]
  | cons v vs ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    have ne (w) (hw : w ∈ vs) : w ≠ v := fun eq => out (eq ▸ hw)
    have set (bit : Bool) (w) (hw : w ∈ vs) (x : VertexSet n) (h : x v = bit) :
        insertVertex w x v = bit := by simp [insertVertex,beq_eq_false_iff_ne.mpr (Ne.symm (ne w hw)),h]
    let g := fun x : VertexSet n => ((v::vs).all x).toNat*f x
    have off := cubeSum_congr_at (a := a) (b := b) vs s (fresh _ (List.mem_cons_self ..))
      (set false) g (fun _ => 0) (fun x hx => by simp [g,hx])
    have onbit : insertVertex v s v = true := by simp [insertVertex]
    have on := cubeSum_congr_at (a := a) (b := b) vs (insertVertex v s) onbit (set true)
      g (fun x => (vs.all x).toNat*f x) (fun x hx => by simp [g,hx])
    have eqn : addList (insertVertex v s) vs = addList s (v::vs) := by
      funext w
      by_cases h : w = v
      · simp [addList,h,insertVertex]
      · simp [addList,insertVertex,beq_eq_false_iff_ne.mpr h,h]
    rw [cubeSum,off,on,cubeSum_const hab,ih _ nd (fun w hw => by
      simp [insertVertex,beq_eq_false_iff_ne.mpr (ne w hw),fresh _ (List.mem_cons_of_mem _ hw)]),eqn]
    simp only [Nat.mul_zero,Nat.zero_add,List.length_cons,Nat.pow_succ]
    ac_rfl

/-- Unnormalized section weight on the complement of B. -/
def sectionWeight (F : Family n) (B : VertexSet n) (a b : Nat) :=
  cubeSum a b (fun x => (F x).toNat) ((List.finRange n).filter (fun w => !B w)) B

private theorem integral_insert_list (vs js : List (Fin n)) (s : VertexSet n) (f : VertexSet n → Nat) :
    cubeSum a b (fun x => f (addList x js)) vs s = cubeSum a b f vs (addList s js) := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    have eqn : addList (insertVertex v s) js = insertVertex v (addList s js) := by
      funext w; simp [addList,insertVertex,Bool.or_left_comm]
    simp [cubeSum,ih,eqn]

theorem fullStar_weight (F : Family n) (B : VertexSet n) (a b : Nat) (hab : a ≤ b) :
    familyWeight (fullStar F B) a b = a^(setCard B)*sectionWeight F B a b := by
  let ins := (List.finRange n).filter B
  let out := (List.finRange n).filter (fun w => !B w)
  have perm : (List.finRange n).Perm (out++ins) :=
    (List.filter_append_perm B (List.finRange n)).symm.trans List.perm_append_comm
  have mem (w : Fin n) : w ∈ ins ↔ B w = true := by simp [ins]
  have zero : addList (fun _ => false) ins = B := by
    funext w
    cases h : B w <;> simp [addList,ins,h]
  have len : ins.length = setCard B := List.countP_eq_length_filter.symm
  let f := fun x => (F x).toNat
  have star (x) : (fullStar F B x).toNat = (ins.all x).toNat * f x := by
    have eqn : containsCore B x = ins.all x := by
      apply Bool.eq_iff_iff.mpr; simp [containsCore_iff,subsetOf,List.all_eq_true,mem]
    change (F x && containsCore B x).toNat = _
    rw [eqn]
    dsimp only [f]
    cases F x <;> cases ins.all x <;> rfl
  rw [section_decomposition _ _ _ _ _ perm]
  unfold sectionWeight
  have merge := integral_insert_list (a := a) (b := b) out ins (fun _ => false) f
  rw [zero] at merge
  change _ = a^(setCard B)*cubeSum a b f out B
  rw [← merge,cubeSum_scale]
  apply cubeSum_congr_at (P := fun x => ∀ w ∈ ins, x w = false) _ _ (by simp)
  · intro v hv x hx w hw
    have off : B v = false := by simpa [out] using (List.mem_filter.mp hv).2
    have ne : w ≠ v := fun eq => by subst w; have := (mem v).mp hw; simp [off] at this
    simp [insertVertex,beq_eq_false_iff_ne.mpr ne,hx w hw]
  · intro x hx
    simp only [star]
    rw [force_all ins x ((List.nodup_finRange n).filter _) hx f hab,len]

theorem full_section_weight (F : Family n) (B : VertexSet n) (a b : Nat) (hab : a ≤ b) :
    familyWeight (sectionFamily F B B) a b = b^(setCard B)*sectionWeight F B a b := by
  let ins := (List.finRange n).filter B
  let out := (List.finRange n).filter (fun w => !B w)
  have perm : (List.finRange n).Perm (out++ins) :=
    (List.filter_append_perm B (List.finRange n)).symm.trans List.perm_append_comm
  have eqfill (x : VertexSet n) : fillSection B B x = addList x ins := by
    funext w; cases h : B w <;> simp [fillSection,addList,ins,h]
  have zero : addList (fun _ => false) ins = B := by
    funext w; cases h : B w <;> simp [addList,ins,h]
  have merge := integral_insert_list (a := a) (b := b) out ins (fun _ => false) (fun x => (F x).toNat)
  rw [zero] at merge
  rw [section_decomposition _ _ _ _ _ perm]
  unfold sectionWeight
  rw [← merge,cubeSum_scale]
  congr 1
  funext s
  have h := cubeSum_congr_at (a := a) (b := b) ins s (P := fun x => addList x ins = addList s ins) rfl
    (by
      intro v hv x hx
      rw [← hx]
      funext w
      by_cases heq : w = v
      · simp [heq,addList,hv]
      · simp [addList,insertVertex,beq_eq_false_iff_ne.mpr heq])
    (fun x => (sectionFamily F B B x).toNat) (fun _ => (F (addList s ins)).toNat)
    (fun x hx => by simp [sectionFamily,eqfill,hx])
  rw [h,cubeSum_const hab]
  simp [ins,setCard,List.countP_eq_length_filter]

private theorem containsCore_of_meet {B x : VertexSet n} :
    setCard B ≤ meetCard B x ↔ containsCore B x = true := by
  let ins := (List.finRange n).filter B
  have count : meetCard B x = ins.countP x := by simp [meetCard,setCard,ins,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm]
  have len : setCard B = ins.length := List.countP_eq_length_filter
  rw [count,len,containsCore_iff]
  constructor
  · intro h w hw
    exact List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) w (by simp [ins,hw])
  · intro h
    exact Nat.le_of_eq (List.countP_eq_length.mpr (fun w hw => h w (List.mem_filter.mp hw).2)).symm

theorem fullStar_add_missing (F : Family n) (B : VertexSet n) (a b : Nat) :
    familyWeight (fullStar F B) a b + missingWeight F B (setCard B) a b = familyWeight F a b := by
  unfold missingWeight familyWeight
  rw [cubeSum_add]
  congr 1
  funext x
  change (F x && containsCore B x).toNat + (F x && decide (meetCard B x < setCard B)).toNat = (F x).toNat
  by_cases h : setCard B ≤ meetCard B x
  · have := containsCore_of_meet.mp h
    simp [this,Nat.not_lt_of_ge h]
  · have ne : containsCore B x ≠ true := fun hx => h (containsCore_of_meet.mpr hx)
    simp [ne,Nat.lt_of_not_ge h]

theorem swapSet_card (B : VertexSet n) (i j : Fin n) (ne : i ≠ j) : setCard (swapSet i j B) = setCard B := by
  have perm := (List.perm_cons_erase (List.mem_finRange i)).trans (List.Perm.cons i
    (List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm ne)).mpr (List.mem_finRange j))))
  unfold setCard
  rw [perm.countP_eq,perm.countP_eq B]
  simp only [List.countP_cons]
  have out := List.countP_congr (l := ((List.finRange n).erase i).erase j) (p := swapSet i j B) (q := B)
    (fun w hw => by
      have wi := ((List.nodup_finRange n).mem_erase_iff.mp (List.erase_subset hw)).1
      have wj := (((List.nodup_finRange n).erase i).mem_erase_iff.mp hw).1
      simp [swapSet,setPair,wi,wj])
  rw [out]
  simp [swapSet,setPair,Ne.symm ne]
  omega

/-- Multiplying by the denominator recovers the original integer count. -/
private def frac (x y : Nat) : Rat := (x : Rat)/(y : Rat)

private theorem frac_spec (x y : Nat) (hy : 0 < y) : frac x y * (y : Rat) = x :=
  Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hy))

private theorem rat_left_comm (a b c : Rat) : a*(b*c)=b*(a*c) := by
  rw [← Rat.mul_assoc,Rat.mul_comm a b,Rat.mul_assoc]

private theorem frac_le {x y z w : Nat} (hy : 0 < y) (hw : 0 < w) :
    frac x y ≤ frac z w ↔ x*w ≤ z*y := by
  have h₁ := frac_spec x y hy
  have h₂ := frac_spec z w hw
  have pos := Rat.mul_pos (Rat.natCast_pos.mpr hy) (Rat.natCast_pos.mpr hw)
  constructor
  · intro h
    have h' := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt pos)
    apply Rat.natCast_le_natCast.mp
    simp only [Rat.natCast_mul]
    rw [← h₁,← h₂]
    simpa only [Rat.mul_comm,rat_left_comm,Rat.mul_assoc] using h'
  · intro h
    apply Rat.le_of_mul_le_mul_right _ pos
    have hh := Rat.natCast_le_natCast.mpr h
    simp only [Rat.natCast_mul] at hh
    rw [← h₁,← h₂] at hh
    simpa only [Rat.mul_comm,rat_left_comm,Rat.mul_assoc] using hh

private theorem frac_mul (x y z w : Nat) (hy : 0 < y) (hw : 0 < w) :
    frac (x*z) (y*w) = frac x y * frac z w := by
  have h := frac_spec (x*z) (y*w) (Nat.mul_pos hy hw)
  have hx := frac_spec x y hy
  have hz := frac_spec z w hw
  have pos := Rat.mul_pos (Rat.natCast_pos.mpr hy) (Rat.natCast_pos.mpr hw)
  simp only [Rat.natCast_mul] at h
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ pos <;>
    rw [h] <;> rw [← hx,← hz] <;> simp only [Rat.mul_assoc,Rat.mul_comm,rat_left_comm,Rat.le_refl]

private theorem frac_pow (x y k : Nat) (hy : 0 < y) : frac (x^k) (y^k) = (frac x y)^k := by
  induction k with
  | zero => simp [frac]; decide +kernel
  | succ k ih => rw [Nat.pow_succ,Nat.pow_succ,frac_mul _ _ _ _ (Nat.pow_pos hy) hy,ih,Rat.pow_succ]

private theorem frac_complement (x y : Nat) (h : x ≤ y) (hy : 0 < y) :
    frac (y-x) y = 1-frac x y := by
  have h₁ := frac_spec (y-x) y hy
  have h₂ := frac_spec x y hy
  have hx := congrArg (fun k : Nat => (k : Rat)) (Nat.sub_add_cancel h)
  simp only [Rat.natCast_add] at hx
  have pos := Rat.natCast_pos.mpr hy
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ pos <;>
    rw [h₁] <;> grind

private def density (F : Family n) (a b : Nat) := frac (familyWeight F a b) (b^n)

private theorem familyWeight_le (F : Family n) (a b : Nat) (hab : a ≤ b) : familyWeight F a b ≤ b^n := by
  rw [← weight_sum n a b hab]
  apply cubeSum_mono
  intro s; cases F s <;> simp

private theorem proper_density_bound (F : Family n) (hi : FamilyTIntersecting F t)
    (up : IsUpset F) (B : VertexSet n) {a b r q : Nat} (k : Nat)
    (hab : a ≤ b) (hb : 0 < b) (hr : r ≤ q) (hq : 0 < q) (bias : frac r q ≤ (1-frac a b)^k) :
    density (properSections F B t) r q ≤ (1-density (sectionFamily F B B) a b)^k := by
  rw [← frac_complement a b hab hb,← frac_pow _ _ k hb,frac_le hq (Nat.pow_pos hb)] at bias
  have h := properSections_product_bound F hi up B k hab hb hr hq bias
  unfold density
  rw [← frac_complement _ _ (familyWeight_le _ _ _ hab) (Nat.pow_pos hb),
    ← frac_pow _ _ k (Nat.pow_pos hb),frac_le (Nat.pow_pos hq) (Nat.pow_pos (Nat.pow_pos hb))]
  simpa only [Nat.mul_comm] using h

private theorem rat_pow_mono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) (k : Nat) : x^k ≤ y^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hx)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans hx h)))

private theorem rat_pow_mul (x : Rat) (k m : Nat) : x^(k*m) = (x^k)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Rat.pow_succ,← ih]
    induction k*m with
    | zero => simp
    | succ j hj =>
      rw [show (j+1)+k = (j+k)+1 by omega,Rat.pow_succ,hj,Rat.pow_succ x j]
      grind

private theorem bernoulli (p : Rat) (hp : 0 ≤ p) (hq : 0 ≤ 1-p) (k : Nat) :
    1-(k : Rat)*p ≤ (1-p)^k := by
  induction k with
  | zero => simp; decide +kernel
  | succ k ih =>
    have h := Rat.mul_le_mul_of_nonneg_right ih hq
    have h' := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (Rat.mul_nonneg hp hp)
    rw [Rat.pow_succ]
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at *
    grind

private theorem first_below (P : Nat → Prop) (p₀ : P 0) {m : Nat} (hm : ¬ P m) :
    ∃ k, P k ∧ ¬ P (k+1) := by
  induction m with
  | zero => exact False.elim (hm p₀)
  | succ m ih =>
    by_cases h : P m
    · exact ⟨m,h,hm⟩
    · exact ih h

private theorem last_power_above {a b r d : Nat} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) (hr : 0 < r) (hd : 0 < d) (hrd : r ≤ d) :
    let p := frac a b
    let u := frac r d
    ∃ k, u ≤ (1-p)^k ∧ (1-p)^(k+1) < u := by
  let p := frac a b
  let u := frac r d
  have pEq : p*(b : Rat) = a := frac_spec _ _ hb
  have uEq : u*(d : Rat) = r := frac_spec _ _ hd
  have bpos := Rat.natCast_pos.mpr hb
  have dpos := Rat.natCast_pos.mpr hd
  have apos := Rat.natCast_pos.mpr ha
  have rpos := Rat.natCast_pos.mpr hr
  have pne : 0 < p := Rat.lt_of_mul_lt_mul_right (by rw [Rat.zero_mul,pEq]; exact apos) (Rat.le_of_lt bpos)
  have une : 0 < u := Rat.lt_of_mul_lt_mul_right (by rw [Rat.zero_mul,uEq]; exact rpos) (Rat.le_of_lt dpos)
  have qpos : 0 ≤ 1-p := by
    have h := Rat.natCast_le_natCast.mpr hab
    have h' : p ≤ 1 := Rat.le_of_mul_le_mul_right (by rw [pEq,Rat.one_mul];exact h) bpos
    grind
  have bound (k : Nat) : (1-p)^k*(1+(k : Rat)*p) ≤ 1 := by
    induction k with
    | zero => simp; decide +kernel
    | succ k ih =>
      have step : (1-p)*(1+((k+1 : Nat) : Rat)*p) ≤ 1+(k : Rat)*p := by
        have h := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (Rat.mul_nonneg (Rat.le_of_lt pne) (Rat.le_of_lt pne))
        have h' := Rat.mul_nonneg (Rat.le_of_lt pne) (Rat.le_of_lt pne)
        simp only [Rat.natCast_add,Rat.natCast_ofNat]
        grind
      rw [Rat.pow_succ,Rat.mul_assoc]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left step (Rat.pow_nonneg qpos)) ih
  have stop : ¬ u ≤ (1-p)^(b*d) := by
    intro high
    have hk := Rat.mul_nonneg (Rat.natCast_nonneg (a := b*d)) (Rat.le_of_lt pne)
    have hh := Rat.mul_le_mul_of_nonneg_right high (show 0 ≤ 1+((b*d : Nat) : Rat)*p by grind)
    have le := Rat.le_trans hh (bound _)
    have large : 1 ≤ ((a*r : Nat) : Rat) := Rat.natCast_le_natCast.mpr (Nat.mul_pos ha hr)
    simp only [Rat.natCast_mul] at large le
    rw [← pEq,← uEq] at large
    grind
  have uSmall : u ≤ 1 := Rat.le_of_mul_le_mul_right (by rw [uEq,Rat.one_mul];exact Rat.natCast_le_natCast.mpr hrd) dpos
  obtain ⟨k,lo,hi⟩ := first_below (fun k => u ≤ (1-p)^k) (by simpa using uSmall) stop
  exact ⟨k,lo,by grind⟩

private theorem frac_bounds {a b : Nat} (hab : a ≤ b) (hb : 0 < b) : 0 ≤ frac a b ∧ frac a b ≤ 1 := by
  rw [show (0 : Rat) = frac 0 1 by decide +kernel,show (1 : Rat) = frac 1 1 by decide +kernel]
  simp [frac_le hb Nat.zero_lt_one,frac_le Nat.zero_lt_one hb,hab]

private theorem frac_add (x y d : Nat) : frac (x+y) d = frac x d + frac y d := by
  simp only [frac,Rat.natCast_add,Rat.div_def,Rat.add_mul]

private def errorDensity (F : Family n) (B : VertexSet n) (t a b : Nat) :=
  frac (missingWeight F B t a b) (b^n)

private theorem density_split (F : Family n) (B : VertexSet n) (hab : a ≤ b) (hb : 0 < b) :
    density F a b = (frac a b)^(setCard B)*density (sectionFamily F B B) a b +
      errorDensity F B (setCard B) a b := by
  let t := setCard B
  have pEq := frac_spec (a^t) (b^t) (Nat.pow_pos hb)
  rw [frac_pow _ _ _ hb] at pEq
  unfold density errorDensity
  rw [← fullStar_add_missing F B a b,frac_add,fullStar_weight F B a b hab,full_section_weight F B a b hab]
  congr 1
  unfold frac
  simp only [Rat.natCast_mul,Rat.div_def]
  change _ = (frac a b)^t * _
  grind

private theorem weak_projection_bound (F : Family n) (hi : FamilyTIntersecting F t) (up : IsUpset F)
    (B : VertexSet n) (ha : 0 < a) (small : 8*(t+2)*a ≤ b)
    (weak : 2*((t+2 : Nat) : Rat)*frac a b ≤ density (sectionFamily F B B) a b) :
    density (properSections F B t) a b ≤ (frac a b)^(t+2) := by
  let p := frac a b
  let q := 1-p
  let D := density (sectionFamily F B B) a b
  have hab : a ≤ b := by
    have := Nat.le_mul_of_pos_left a (by omega : 0 < 8*(t+2)); omega
  have hb : 0 < b := by omega
  have hp := frac_bounds hab hb
  have ep := frac_spec a b hb
  have sp : 8*((t+2 : Nat) : Rat)*p ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hb)
    rw [Rat.mul_assoc,ep,Rat.one_mul]
    have h := Rat.natCast_le_natCast.mpr small
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using h
  have psmall : p ≤ 1/8 := by
    have h : (1 : Rat) ≤ ((t+2 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by omega : 1 ≤ t+2)
    have hp0 : 0 ≤ p := hp.1
    have := Rat.mul_le_mul_of_nonneg_right h hp0
    grind
  have qpos : 0 < q := by dsimp [q]; grind
  have sq : p ≤ q*q := by
    have hq : 1/2 ≤ q := by dsimp [q]; grind
    have h := Rat.mul_le_mul_of_nonneg_right hq (Rat.le_of_lt qpos)
    grind
  have dRange := frac_bounds (familyWeight_le (sectionFamily F B B) _ _ hab) (Nat.pow_pos hb)
  have hD : 0 ≤ 1-D := by change 0 ≤ D ∧ D ≤ 1 at dRange; grind
  have bd := bernoulli p hp.1 (Rat.le_of_lt qpos) (2*(t+2))
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at bd
  have weak' : 1-D ≤ q^(2*(t+2)) := by change _ ≤ D at weak; change _ ≤ q^_ at bd; grind
  obtain ⟨k,ok,stop⟩ := last_power_above ha hb hab ha hb hab
  have h := proper_density_bound F hi up B k hab hb hab hb ok
  have bound₁ := rat_pow_mono hD weak' k
  have upper : (q^k)^2 ≤ p := by
    change q^(k+1) < p at stop
    rw [Rat.pow_succ] at stop
    have hp2 := rat_pow_mono (Rat.le_of_lt (Rat.mul_pos (Rat.pow_pos qpos) qpos)) (Rat.le_of_lt stop) 2
    have pp : 0 < p := Rat.lt_of_mul_lt_mul_right
      (by rw [Rat.zero_mul,ep];exact Rat.natCast_pos.mpr ha) (Rat.le_of_lt (Rat.natCast_pos.mpr hb))
    apply Rat.le_of_mul_le_mul_right _ pp
    have h'' := Rat.mul_le_mul_of_nonneg_left sq (Rat.pow_nonneg (Rat.pow_nonneg (Rat.le_of_lt qpos) (n := k)) (n := 2))
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at hp2 h'' ⊢
    grind
  have finish := rat_pow_mono (Rat.pow_nonneg (Rat.pow_nonneg (Rat.le_of_lt qpos))) upper (t+2)
  rw [← rat_pow_mul,← rat_pow_mul] at finish
  rw [← rat_pow_mul] at bound₁
  have eqn : 2*(t+2)*k = k*(2*(t+2)) := by ac_rfl
  rw [eqn] at bound₁
  exact Rat.le_trans h (Rat.le_trans bound₁ finish)

private theorem weak_center_recovers (F : Family n) (hi : FamilyTIntersecting F t) (up : IsUpset F)
    (B : VertexSet n) (ha : 0 < a) (small : 8*(t+2)*a ≤ b)
    (weak : 2*((t+2 : Nat) : Rat)*frac a b ≤ density (sectionFamily F B B) a b) :
    errorDensity F B t a b ≤ (frac a b)^(t+2) := by
  have hb := Nat.lt_of_lt_of_le ha (Nat.le_trans (Nat.le_mul_of_pos_left a (by omega : 0 < 8*(t+2))) small)
  apply Rat.le_trans _ (weak_projection_bound F hi up B ha small weak)
  exact (frac_le (Nat.pow_pos hb) (Nat.pow_pos hb)).mpr (Nat.mul_le_mul_right _ (missingWeight_le_properSections ..))

private def initialCore (n t : Nat) : VertexSet n := ((List.finRange n).take t).contains

private theorem initial_card (ht : t ≤ n) : setCard (initialCore n t) = t := by
  let B := (List.finRange n).take t
  have nd := (List.nodup_finRange n).sublist (List.take_sublist t (List.finRange n))
  have eqn : ((List.finRange n).filter (initialCore n t)).Perm B :=
    List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) nd |>.mpr (by simp [initialCore])
  rw [setCard,List.countP_eq_length_filter,eqn.length_eq]
  simp [B,Nat.min_eq_left ht]

private theorem shifted_error (F : Family n) (hi : FamilyTIntersecting F t) (closed : FullyShifted F)
    (ht : t ≤ n) (ha : 0 < a) (hab : a < b) :
    let p := frac a b
    errorDensity F (initialCore n t) t a b * (1-p)^t ≤ p^t*(1-(1-p)^t) := by
  let B := (List.finRange n).take t
  let J := initialCore n t
  have card : setCard J = t := initial_card ht
  have same (x : VertexSet n) : containsCore J x = B.all x := by
    apply Bool.eq_iff_iff.mpr
    simp [containsCore_iff,subsetOf,J,initialCore,B,List.all_eq_true]
  have bad (x : VertexSet n) : decide (meetCard J x < t) = !B.all x := by
    have h := containsCore_of_meet (B := J) (x := x)
    rw [card,same] at h
    cases hb : B.all x <;> simp_all <;> omega
  have h := reflect_first_hit F hi closed ht ha hab
  change familyWeight (fun x => F x && !B.all x) a b * (b-a)^t*b^t ≤ _ at h
  simp only [← bad] at h
  change missingWeight F J t a b * (b-a)^t*b^t ≤ _ at h
  have hb : 0 < b := by omega
  have qLe := Nat.pow_le_pow_left (Nat.sub_le b a) t
  dsimp only
  rw [← frac_complement a b (Nat.le_of_lt hab) hb,← frac_pow _ _ t hb,← frac_pow _ _ t hb,
    ← frac_complement _ _ qLe (Nat.pow_pos hb)]
  unfold errorDensity
  rw [← frac_mul _ _ _ _ (Nat.pow_pos hb) (Nat.pow_pos hb),← frac_mul _ _ _ _ (Nat.pow_pos hb) (Nat.pow_pos hb),
    frac_le (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos hb)) (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos hb))]
  have h' := Nat.mul_le_mul_right (b^t) h
  simpa only [Nat.mul_assoc] using h'

private theorem rat_p_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < frac a b :=
  Rat.lt_of_mul_lt_mul_right (by rw [Rat.zero_mul,frac_spec _ _ hb];exact Rat.natCast_pos.mpr ha)
    (Rat.le_of_lt (Rat.natCast_pos.mpr hb))

private theorem rat_p_small {a b t : Nat} (ha : 0 < a) (small : 8*(t+2)*a ≤ b) :
    0 < frac a b ∧ frac a b ≤ 1 ∧ ((t : Nat) : Rat)*frac a b ≤ 1/2 := by
  have hab := Nat.le_trans (Nat.le_mul_of_pos_left a (by omega : 0 < 8*(t+2))) small
  have hb := Nat.lt_of_lt_of_le ha hab
  refine ⟨rat_p_pos ha hb,(frac_bounds hab hb).2,?_⟩
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr hb)
  rw [Rat.mul_assoc,frac_spec _ _ hb]
  have hh := Rat.natCast_le_natCast.mpr (Nat.le_trans
    (Nat.mul_le_mul_right a (by omega : 2*t ≤ 8*(t+2))) small)
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at hh
  grind

private theorem heavy_shifted_center (F : Family n) (hi : FamilyTIntersecting F t) (closed : FullyShifted F)
    (hn : t ≤ n) (ha : 0 < a) (small : 8*(t+2)*a ≤ b)
    (heavy : 6*((t+2 : Nat) : Rat)*(frac a b)^(t+1) < density F a b) :
    4*((t+2 : Nat) : Rat)*frac a b ≤ density (sectionFamily F (initialCore n t) (initialCore n t)) a b := by
  have bound := Nat.le_trans (Nat.mul_le_mul_right a (by omega : 2 ≤ 8*(t+2))) small
  have hab : a < b := by omega
  have hb : 0 < b := by omega
  let p := frac a b
  let q := 1-p
  let J := initialCore n t
  let err := errorDensity F J t a b
  let d := density (sectionFamily F J J) a b
  obtain ⟨pp,one,half⟩ := rat_p_small ha small
  change 0 < p at pp
  change p ≤ 1 at one
  change (t : Rat)*p ≤ 1/2 at half
  have lb := bernoulli p (Rat.le_of_lt pp) (by dsimp [p];grind : 0 ≤ 1-p) t
  change 1-(t : Rat)*p ≤ q^t at lb
  have err0 : 0 ≤ err := by
    dsimp [err,errorDensity,frac,Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pow_pos hb))))
  have h := shifted_error F hi closed hn ha hab
  change err*q^t ≤ p^t*(1-q^t) at h
  have h₁ := Rat.mul_le_mul_of_nonneg_left (show (1/2 : Rat) ≤ q^t by grind) err0
  have h₂ := Rat.mul_le_mul_of_nonneg_left (show 1-q^t ≤ (t : Rat)*p by grind) (Rat.pow_nonneg (Rat.le_of_lt pp) (n := t))
  have split := density_split F J (Nat.le_of_lt hab) hb
  rw [initial_card hn] at split
  change density F a b = p^t*d+err at split
  change 6*((t+2 : Nat) : Rat)*p^(t+1) < density F a b at heavy
  change 4*((t+2 : Nat) : Rat)*p ≤ d
  apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos pp (n := t))
  rw [Rat.pow_succ] at heavy
  simp only [Rat.natCast_add,Rat.natCast_ofNat] at *
  have hp := Rat.mul_nonneg (Rat.pow_nonneg (Rat.le_of_lt pp) (n := t)) (Rat.le_of_lt pp)
  grind

private theorem unshift_density (F : Family n) (B : VertexSet n) (i j : Fin n) (lt : i < j)
    (ha : 0 < a) (hab : a ≤ b) :
    let C := swapSet i j B
    density (sectionFamily (shiftFam F i j) B B) a b ≤
      density (sectionFamily F B B) a b + density (sectionFamily F C C) a b := by
  have h := unshift_star_bound F B i j lt a b
  simp only [fullStar_weight _ _ _ _ hab,swapSet_card B i j (Fin.ne_of_lt lt),← Nat.mul_add] at h
  have hh := Nat.le_of_mul_le_mul_left h (Nat.pow_pos ha)
  dsimp only
  unfold density
  rw [← frac_add,frac_le (Nat.pow_pos (Nat.lt_of_lt_of_le ha hab)) (Nat.pow_pos (Nat.lt_of_lt_of_le ha hab))]
  apply Nat.mul_le_mul_right
  simp only [full_section_weight _ _ _ _ hab,swapSet_card B i j (Fin.ne_of_lt lt),← Nat.mul_add]
  exact Nat.mul_le_mul_left _ hh

private theorem heavy_has_vertices (F : Family n) (hi : FamilyTIntersecting F t) (hab : a ≤ b)
    (pos : 0 < density F a b) : t ≤ n := by
  by_cases h : ∃ s, F s = true
  · obtain ⟨s,hs⟩ := h
    exact Nat.le_trans (hi s s hs hs) (by simpa [meetCard,setCard] using
      (List.countP_le_length (l := List.finRange n) (p := fun w => s w && s w)))
  · have zero : F = fun _ => false := by
      funext s; cases hs : F s <;> first | rfl | exact False.elim (h ⟨s,hs⟩)
    subst F
    have eqn : familyWeight (fun _ : VertexSet n => false) a b = 0 := by
      simpa [familyWeight] using cubeSum_const hab (List.finRange n) (fun _ => false) 0
    simp [density,eqn,frac,Rat.div_def] at pos

private theorem heavy_core (F : Family n) (hi : FamilyTIntersecting F t) (up : IsUpset F)
    (ha : 0 < a) (small : 8*(t+2)*a ≤ b)
    (heavy : 6*((t+2 : Nat) : Rat)*(frac a b)^(t+1) < density F a b) :
    ∃ B, setCard B = t ∧ 4*((t+2 : Nat) : Rat)*frac a b ≤ density (sectionFamily F B B) a b := by
  let p := frac a b
  let L : Rat := ((t+2 : Nat) : Rat)
  obtain ⟨pp,one,_⟩ := rat_p_small ha small
  have hab := Nat.le_trans (Nat.le_mul_of_pos_left a (by omega : 0 < 8*(t+2))) small
  have hb := Nat.lt_of_lt_of_le ha hab
  change 0 < p at pp
  change p ≤ 1 at one
  have Lpos : 1 ≤ L := Rat.natCast_le_natCast.mpr (by omega : 1 ≤ t+2)
  obtain ⟨steps,legal,closed⟩ := exists_fully_shifted F
  induction steps generalizing F with
  | nil =>
    have h0 : 0 ≤ 6*L*p^(t+1) := Rat.mul_nonneg (by grind) (Rat.pow_nonneg (Rat.le_of_lt pp))
    have hn := heavy_has_vertices F hi hab (show 0 < density F a b by change 6*L*p^(t+1) < _ at heavy; grind)
    exact ⟨initialCore n t,initial_card hn,heavy_shifted_center F hi closed hn ha small heavy⟩
  | cons ij steps ih =>
    obtain ⟨i,j⟩ := ij
    have lt := legal (i,j) (List.mem_cons_self ..)
    let G := shiftFam F i j
    have same : density G a b = density F a b := by simp [G,density,shift_preserves_weight _ _ _ lt]
    obtain ⟨B,hB,strong⟩ := ih G (shift_preserves_t_intersection F hi i j lt)
      (shift_preserves_upset F up i j) (by rwa [same]) (fun x hx => legal x (List.mem_cons_of_mem _ hx)) closed
    let C := swapSet i j B
    have hC : setCard C = t := (swapSet_card B i j (Fin.ne_of_lt lt)).trans hB
    have bound := unshift_density F B i j lt ha hab
    have weak : ∃ J, setCard J = t ∧ 2*L*p ≤ density (sectionFamily F J J) a b := by
      by_cases h : 2*L*p ≤ density (sectionFamily F B B) a b
      · exact ⟨B,hB,h⟩
      · refine ⟨C,hC,?_⟩
        change 4*L*p ≤ density (sectionFamily G B B) a b at strong
        change density (sectionFamily G B B) a b ≤ _ + density (sectionFamily F C C) a b at bound
        grind
    obtain ⟨J,hJ,hw⟩ := weak
    refine ⟨J,hJ,?_⟩
    have err := weak_center_recovers F hi up J ha small hw
    have split := density_split F J hab hb
    rw [hJ] at split
    change 6*L*p^(t+1) < _ at heavy
    change _ = p^t*_ + _ at split
    change _ ≤ p^(t+2) at err
    change 4*L*p ≤ _
    apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos pp (n := t))
    have pos := Rat.le_of_lt (Rat.pow_pos pp (n := t+1))
    have le₁ := Rat.mul_le_mul_of_nonneg_left one pos
    have le₂ := Rat.mul_le_mul_of_nonneg_right Lpos pos
    have nonneg := Rat.mul_nonneg (show 0 ≤ L by grind) pos
    simp only [Rat.pow_succ,Rat.one_mul,Rat.mul_one] at le₁ le₂ err heavy nonneg
    grind only

private theorem error_le_total (F : Family n) (J : VertexSet n) (t a b : Nat) :
    missingWeight F J t a b ≤ familyWeight F a b := by
  apply cubeSum_mono
  intro s
  change (F s && decide (meetCard J s < t)).toNat ≤ (F s).toNat
  cases F s <;> cases decide (meetCard J s < t) <;> decide +kernel

private theorem count_criterion (M n t a b : Nat) (hb : 0 < b) :
    frac M (b^n) ≤ 6*((t+2 : Nat) : Rat)*(frac a b)^(t+1) ↔
      M*b^(t+1) ≤ 6*(t+2)*a^(t+1)*b^n := by
  have coeff : (6 : Rat)*((t+2 : Nat) : Rat) = frac (6*(t+2)) 1 := by simp [frac,Rat.div_def,show (1 : Rat)⁻¹ = 1 by decide +kernel]
  rw [coeff,← frac_pow _ _ _ hb,← frac_mul _ _ _ _ Nat.zero_lt_one (Nat.pow_pos hb)]
  rw [frac_le (Nat.pow_pos hb) (Nat.mul_pos Nat.zero_lt_one (Nat.pow_pos hb)),Nat.one_mul]

private theorem error_criterion (F : Family n) (J : VertexSet n) {t a b : Nat} (hb : 0 < b) :
    errorDensity F J t a b ≤ 6*((t+2 : Nat) : Rat)*(frac a b)^(t+1) ↔
      missingWeight F J t a b*b^(t+1) ≤ 6*(t+2)*a^(t+1)*b^n := count_criterion _ _ _ _ _ hb

private theorem strong_error (F : Family n) (hi : FamilyTIntersecting F t) (up : IsUpset F) (B : VertexSet n)
    (ha : 0 < a) (small : 8*(t+2)*a ≤ b)
    (strong : 4*((t+2 : Nat) : Rat)*frac a b ≤ density (sectionFamily F B B) a b) :
    missingWeight F B t a b*b^(t+1) ≤ 6*(t+2)*a^(t+1)*b^n := by
  let p := frac a b
  let L : Rat := ((t+2 : Nat) : Rat)
  have hab := Nat.le_trans (Nat.le_mul_of_pos_left a (by omega : 0 < 8*(t+2))) small
  have hb := Nat.lt_of_lt_of_le ha hab
  apply (error_criterion _ _ hb).mp
  obtain ⟨pp,one,_⟩ := rat_p_small ha small
  change 0 < p at pp
  have Lpos : 1 ≤ L := Rat.natCast_le_natCast.mpr (by omega : 1 ≤ t+2)
  change 4*L*p ≤ _ at strong
  have hL := Rat.mul_le_mul_of_nonneg_right Lpos (Rat.le_of_lt pp)
  have bound := weak_center_recovers F hi up B ha small (by change 2*L*p ≤ _;grind)
  change _ ≤ p^(t+2) at bound
  change _ ≤ 6*L*p^(t+1)
  have h := Rat.mul_le_mul_of_nonneg_left (show p ≤ 6*L by change p ≤ 1 at one;grind)
    (Rat.pow_nonneg (Rat.le_of_lt pp) (n := t+1))
  rw [Rat.pow_succ p (t+1)] at bound
  grind

private theorem light_error (F : Family n) (J : VertexSet n) (t : Nat) (hb : 0 < b)
    (light : density F a b ≤ 6*((t+2 : Nat) : Rat)*(frac a b)^(t+1)) :
    missingWeight F J t a b*b^(t+1) ≤ 6*(t+2)*a^(t+1)*b^n := by
  apply (error_criterion _ _ hb).mp
  apply Rat.le_trans _ light
  apply (frac_le (Nat.pow_pos hb) (Nat.pow_pos hb)).mpr
  exact Nat.mul_le_mul_right _ (error_le_total ..)

theorem small_bias_core (F : Family n) (hi : FamilyTIntersecting F t) (up : IsUpset F)
    (_ht : 1 ≤ t) (ha : 0 < a) (small : 8*(t+2)*a ≤ b) :
    ∃ J : VertexSet n, setCard J ≤ t ∧
      missingWeight F J t a b*b^(t+1) ≤ 6*(t+2)*a^(t+1)*b^n := by
  by_cases light : density F a b ≤ 6*((t+2 : Nat) : Rat)*(frac a b)^(t+1)
  · have hb := Nat.lt_of_lt_of_le ha (Nat.le_trans (Nat.le_mul_of_pos_left a (by omega : 0 < 8*(t+2))) small)
    exact ⟨fun _ => false,by simp [setCard],light_error _ _ _ hb light⟩
  · obtain ⟨B,card,strong⟩ := heavy_core F hi up ha small (by grind)
    exact ⟨B,Nat.le_of_eq card,strong_error F hi up B ha small strong⟩

private theorem density_mono (F : Family n) (up : IsUpset F) (ha : a ≤ b) (hr : r ≤ q)
    (hb : 0 < b) (hq : 0 < q) (order : frac a b ≤ frac r q) : density F a b ≤ density F r q := by
  exact (frac_le (Nat.pow_pos hb) (Nat.pow_pos hq)).mpr
    (bias_mono F up ha hr hb hq ((frac_le hb hq).mp order))

private theorem complement_density (F : Family n) (hab : a ≤ b) (hb : 0 < b) :
    density (fun s => !F s) a b = 1-density F a b := by
  have h := familyWeight_complement F a b hab
  have eqn : familyWeight (fun s => !F s) a b = b^n-familyWeight F a b := by omega
  unfold density
  rw [eqn,frac_complement _ _ (familyWeight_le _ _ _ hab) (Nat.pow_pos hb)]

private theorem half_amplification (F : Family n) (up : IsUpset F) (ha : 0 < a)
    (small : 8*a ≤ b) (dense : 2*frac a b ≤ density F a b) : 1/2 < density F 1 2 := by
  let p := frac a b
  let q := 1-p
  have hb : 0 < b := by omega
  have hab : a ≤ b := by omega
  have pp := rat_p_pos ha hb
  have ps : p ≤ 1/8 := (frac_le (x := a) (z := 1) hb (by decide +kernel : 0 < 8)).mpr (by omega)
  change 0 < p at pp
  have qp : 0 < q := by dsimp [q];grind
  obtain ⟨k,low,stop⟩ := last_power_above ha hb hab (by decide +kernel : 0 < 1)
    (by decide +kernel : 0 < 2) (by decide +kernel : 1 ≤ 2)
  change 1/2 ≤ q^k at low
  change q^(k+1) < 1/2 at stop
  rw [Rat.pow_succ] at stop
  have qle := Nat.pow_le_pow_left (Nat.sub_le b a) k
  have bp := Nat.pow_pos hb (n := k)
  let den := b^k
  let num := den-(b-a)^k
  have pu : frac num den = 1-q^k := by
    rw [frac_complement _ _ qle bp,frac_pow _ _ _ hb,frac_complement _ _ hab hb]
  have ub := union_product_bound F up a b k hab
  have mass : density (fun x => !F x) num den ≤ (1-density F a b)^k := by
    unfold density
    rw [← frac_complement _ _ (familyWeight_le _ _ _ hab) (Nat.pow_pos hb),← frac_pow _ _ _ (Nat.pow_pos hb)]
    apply (frac_le (Nat.pow_pos bp) (Nat.pow_pos (Nat.pow_pos hb))).mpr
    have eqn : den^n = (b^n)^k := by dsimp [den];rw [← Nat.pow_mul,Nat.mul_comm k n,Nat.pow_mul]
    rw [eqn]
    exact Nat.mul_le_mul_right _ ub
  have inc := density_mono F up (Nat.sub_le ..) (by decide +kernel : 1 ≤ 2) bp
    (by decide +kernel : 0 < 2) (show frac num den ≤ frac 1 2 by rw [pu];change 1-q^k ≤ 1/2;grind)
  rw [complement_density F (Nat.sub_le ..) bp] at mass
  have dRange := frac_bounds (familyWeight_le F _ _ hab) (Nat.pow_pos hb)
  change 0 ≤ density F a b ∧ density F a b ≤ 1 at dRange
  have pq : 1-density F a b ≤ q^2 := by
    change 2*p ≤ _ at dense
    have h := Rat.mul_nonneg (Rat.le_of_lt pp) (Rat.le_of_lt pp)
    dsimp [q]; simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul];grind
  have dBound := rat_pow_mono (show 0 ≤ 1-density F a b by grind) pq k
  have eqn : (q^2)^k = q^k*q^k := by
    rw [← rat_pow_mul,Nat.mul_comm,rat_pow_mul]
    simp [Rat.pow_succ]
  rw [eqn] at dBound
  have hq : 3/4 ≤ q := by dsimp [q];grind
  have sq := Rat.mul_le_mul_of_nonneg_right hq (Rat.le_of_lt qp)
  have sq' : 1/2 < q*q := by grind
  have pos := Rat.pow_pos qp (n := k)
  have h₁ := Rat.mul_lt_mul_of_pos_right stop (Rat.mul_pos pos qp)
  have h₂ := Rat.mul_lt_mul_of_pos_left stop (show (0 : Rat) < 1/2 by decide +kernel)
  have h₃ := Rat.mul_lt_mul_of_pos_left sq' (Rat.mul_pos pos pos)
  grind only

private def isolatedSection (F : Family n) (B C : VertexSet n) : Family n := fun x =>
  F (fun w => B w || (!C w && x w))

private theorem isolated_up {F : Family n} (up : IsUpset F) (B C : VertexSet n) : IsUpset (isolatedSection F B C) := by
  intro x y h
  apply up
  intro w hw
  cases hb : B w <;> cases hc : C w <;> simp_all [subsetOf]

private theorem isolated_cross (F : Family n) (hi : FamilyTIntersecting F t) {B C : VertexSet n}
    (cardB : setCard B = t) (cardC : setCard C = t) (ne : B ≠ C) :
    CrossIntersecting (isolatedSection F B C) (isolatedSection F C B) := by
  have strict : meetCard B C < t := by
    apply Nat.lt_of_not_ge
    intro le
    have bc := containsCore_iff.mp (containsCore_of_meet.mp (cardB ▸ le))
    have symm : meetCard B C = meetCard C B := by simp [meetCard,Bool.and_comm]
    rw [symm] at le
    have cb := containsCore_iff.mp (containsCore_of_meet.mp (cardC ▸ le))
    exact ne (funext (fun w => Bool.eq_iff_iff.mpr ⟨bc w,cb w⟩))
  intro x y hx hy
  apply Classical.byContradiction
  intro disjoint
  have bound := hi _ _ hx hy
  have upper : meetCard (fun w => B w || (!C w && x w)) (fun w => C w || (!B w && y w)) ≤ meetCard B C := by
    apply List.countP_mono_left
    intro w _ hw
    cases hb : B w <;> cases hc : C w <;> simp_all
    simp [disjoint w hw.1] at hw
  exact Nat.not_lt_of_ge (Nat.le_trans bound upper) strict

private theorem coord_weight (v : Fin n) (hab : a ≤ b) :
    b*familyWeight (fun x => x v) a b = a*b^n := by
  let tail := (List.finRange n).erase v
  have perm := (List.perm_cons_erase (List.mem_finRange v)).trans
    (List.perm_append_comm (l₁ := [v]) (l₂ := tail))
  rw [section_decomposition _ _ _ _ _ perm]
  have eqn := cubeSum_congr_at (a := a) (b := b) tail (fun _ => false) (P := fun x => x v = false) rfl
    (by
      intro w hw x hx
      have ne := ((List.nodup_finRange n).mem_erase_iff.mp hw).1
      simp [insertVertex,beq_eq_false_iff_ne.mpr (Ne.symm ne),hx])
    (cubeSum a b (fun x => (x v).toNat) [v]) (fun _ => a) (fun x hx => by simp [cubeSum,insertVertex,hx])
  rw [eqn,cubeSum_const hab]
  have len := perm.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_finRange] at len
  conv => rhs; rw [len,Nat.pow_succ]
  ac_rfl

private def anyBit (ls : List (Fin n)) : Family n := fun x => ls.any x

private theorem any_weight (ls : List (Fin n)) (hab : a ≤ b) :
    b*familyWeight (anyBit ls) a b ≤ ls.length*a*b^n := by
  induction ls with
  | nil =>
    simp [anyBit,familyWeight,cubeSum_const hab]
  | cons v vs ih =>
    have union : familyWeight (anyBit (v::vs)) a b ≤ familyWeight (fun x => x v) a b + familyWeight (anyBit vs) a b := by
      unfold familyWeight
      rw [cubeSum_add]
      apply cubeSum_mono
      intro x
      simp only [anyBit,List.any_cons]
      cases x v <;> cases vs.any x <;> decide +kernel
    have h := Nat.mul_le_mul_left b union
    rw [Nat.mul_add,coord_weight v hab] at h
    simp only [List.length_cons,Nat.succ_mul,Nat.add_mul]
    omega

private theorem isolation_cost (F : Family n) (B C : VertexSet n) (hab : a ≤ b) (hb : 0 < b) :
    density (sectionFamily F B B) a b ≤ density (isolatedSection F B C) a b + (setCard C : Rat)*frac a b := by
  let ls := (List.finRange n).filter C
  let G := sectionFamily F B B
  let D := isolatedSection F B C
  have union : familyWeight G a b ≤ familyWeight D a b + familyWeight (anyBit ls) a b := by
    unfold familyWeight; rw [cubeSum_add]
    apply cubeSum_mono
    intro x
    cases h : anyBit ls x
    · have absent (w) (hw : C w = true) : x w = false := by
        have h' : ls.any x = false := h
        simpa using List.any_eq_false.mp h' w (by simp [ls,hw])
      have same : fillSection B B x = fun w => B w || (!C w && x w) := by
        funext w; cases hb : B w <;> cases hc : C w <;> simp_all [fillSection]
      simp [G,D,sectionFamily,isolatedSection,same]
    · cases G x <;> cases D x <;> decide +kernel
  have len : ls.length = setCard C := List.countP_eq_length_filter.symm
  have u : density G a b ≤ density D a b + density (anyBit ls) a b := by
    unfold density; rw [← frac_add,frac_le (Nat.pow_pos hb) (Nat.pow_pos hb)]
    exact Nat.mul_le_mul_right _ union
  apply Rat.le_trans u
  have h := any_weight ls hab
  rw [len,Nat.mul_comm b] at h
  have h' := (frac_le (Nat.pow_pos hb) hb).mpr h
  change density (anyBit ls) a b ≤ frac (setCard C * a) b at h'
  have eqn : frac (setCard C*a) b = (setCard C : Rat)*frac a b := by simp [frac,Rat.div_def,Rat.mul_assoc]
  rw [eqn] at h'
  grind

private theorem distinct_heavy_impossible (F : Family n) (hi : FamilyTIntersecting F t) (up : IsUpset F)
    (B C : VertexSet n) (hB : setCard B = t) (hC : setCard C = t)
    {a b r q : Nat} (ha : 0 < a) (hr : 0 < r) (s₁ : 8*(t+2)*a ≤ b) (s₂ : 8*(t+2)*r ≤ q)
    (d₁ : 4*((t+2 : Nat) : Rat)*frac a b ≤ density (sectionFamily F B B) a b)
    (d₂ : 4*((t+2 : Nat) : Rat)*frac r q ≤ density (sectionFamily F C C) r q) : B = C := by
  apply Classical.byContradiction
  intro ne
  have boost (J K : VertexSet n) (hK : setCard K = t) {x y : Nat} (hx : 0 < x)
      (sm : 8*(t+2)*x ≤ y) (strong : 4*((t+2 : Nat) : Rat)*frac x y ≤ density (sectionFamily F J J) x y) :
      1/2 < density (isolatedSection F J K) 1 2 := by
    have small := Nat.le_trans (Nat.mul_le_mul_right x (by omega : 8 ≤ 8*(t+2))) sm
    have hy : 0 < y := by omega
    apply half_amplification _ (isolated_up up J K) hx small
    have cost := isolation_cost F J K (by omega : x ≤ y) hy
    rw [hK] at cost
    have ppos := rat_p_pos hx hy
    have tp := Rat.mul_nonneg (Rat.natCast_nonneg (a := t)) (Rat.le_of_lt ppos)
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at strong
    grind
  have lhs := boost B C hC ha s₁ d₁
  have rhs := boost C B hB hr s₂ d₂
  have h := complement_coupling _ _ (isolated_cross F hi hB hC ne) 1 2 (by decide +kernel)
  change familyWeight _ 1 2 + familyWeight _ 1 2 ≤ 2^n at h
  have bound := (frac_le (x := familyWeight (isolatedSection F B C) 1 2 + familyWeight (isolatedSection F C B) 1 2)
    (z := 1) (Nat.pow_pos (by decide +kernel : 0 < 2) (n := n)) Nat.zero_lt_one).mpr (by simpa using h)
  rw [frac_add] at bound
  change density (isolatedSection F B C) 1 2 + density (isolatedSection F C B) 1 2 ≤ frac 1 1 at bound
  rw [show frac 1 1 = 1 by decide +kernel] at bound
  grind only

theorem small_bias_core_simultaneous (F : Family n) (hi : FamilyTIntersecting F t) (up : IsUpset F)
    (_ht : 1 ≤ t) : ∃ J : VertexSet n, setCard J ≤ t ∧ ∀ a b : Nat, 0 < a → 8*(t+2)*a ≤ b →
      missingWeight F J t a b*b^(t+1) ≤ 6*(t+2)*a^(t+1)*b^n := by
  let Heavy := fun a b => 6*((t+2 : Nat) : Rat)*(frac a b)^(t+1) < density F a b
  by_cases ex : ∃ a b, 0 < a ∧ 8*(t+2)*a ≤ b ∧ Heavy a b
  · obtain ⟨r,q,hr,sq,d⟩ := ex
    obtain ⟨B,hB,strong⟩ := heavy_core F hi up hr sq d
    refine ⟨B,Nat.le_of_eq hB,?_⟩
    intro a b ha small
    by_cases h : Heavy a b
    · obtain ⟨C,hC,other⟩ := heavy_core F hi up ha small h
      have eqn := distinct_heavy_impossible F hi up B C hB hC hr ha sq small strong other
      exact eqn ▸ strong_error F hi up C ha small other
    · have hb := Nat.lt_of_lt_of_le ha (Nat.le_trans (Nat.le_mul_of_pos_left a (by omega : 0 < 8*(t+2))) small)
      exact light_error F B t hb (by dsimp [Heavy] at h;grind)
  · refine ⟨fun _ => false,by simp [setCard],?_⟩
    intro a b ha small
    have h : ¬ Heavy a b := fun hh => ex ⟨a,b,ha,small,hh⟩
    have hb := Nat.lt_of_lt_of_le ha (Nat.le_trans (Nat.le_mul_of_pos_left a (by omega : 0 < 8*(t+2))) small)
    exact light_error F _ t hb (by dsimp [Heavy] at h;grind)

theorem palette_core (F : Family n) (hi : FamilyTIntersecting F t) (up : IsUpset F)
    (ha : 0 < a) (small : 8*(t+2)*a ≤ b) :
    ∃ B : VertexSet n, setCard B ≤ t ∧ familyWeight (properSections F B t) a b*b^(t+1) ≤
      6*(t+2)*a^(t+1)*b^n := by
  classical
  let p := frac a b
  let L : Rat := ((t+2 : Nat) : Rat)
  have hab := Nat.le_trans (Nat.le_mul_of_pos_left a (by omega : 0 < 8*(t+2))) small
  have hb := Nat.lt_of_lt_of_le ha hab
  by_cases light : density F a b ≤ 6*L*p^(t+1)
  · let B : VertexSet n := fun _ => false
    refine ⟨B,by simp [B,setCard],(count_criterion _ _ _ _ _ hb).mp (Rat.le_trans ?_ light)⟩
    apply (frac_le (Nat.pow_pos hb) (Nat.pow_pos hb)).mpr
    apply Nat.mul_le_mul_right
    apply cubeSum_mono
    intro x
    cases h : properSections F B t x
    · simp
    · obtain ⟨S,_,hs⟩ := of_decide_eq_true h
      have eqn : fillSection B S x = x := rfl
      change F (fillSection B S x) = true at hs
      simp [eqn] at hs
      simp [hs]
  · obtain ⟨B,hB,strong⟩ := heavy_core F hi up ha small (by grind)
    refine ⟨B,Nat.le_of_eq hB,(count_criterion _ _ _ _ _ hb).mp ?_⟩
    obtain ⟨pp,one,_⟩ := rat_p_small ha small
    change 0 < p at pp
    have Lpos : 1 ≤ L := Rat.natCast_le_natCast.mpr (by omega : 1 ≤ t+2)
    change 4*L*p ≤ _ at strong
    have := Rat.mul_le_mul_of_nonneg_right Lpos (Rat.le_of_lt pp)
    have h := weak_projection_bound F hi up B ha small (by change 2*L*p ≤ _;grind)
    change _ ≤ p^(t+2) at h
    change density _ a b ≤ 6*L*p^(t+1)
    have hh := Rat.mul_le_mul_of_nonneg_left (show p ≤ 6*L by change p ≤ 1 at one;grind)
      (Rat.pow_nonneg (Rat.le_of_lt pp) (n := t+1))
    rw [Rat.pow_succ p (t+1)] at h
    grind

private def pin (v : Fin n) (z : Bool) (s : VertexSet n) : VertexSet n :=
  fun w => if w = v then z else s w

private theorem split_one_91 (F : Family n) (v : Fin n) :
    91*density F 3 91 = 88*density (fun x => F (pin v false x)) 3 91 + 3*density (fun x => F (pin v true x)) 3 91 := by
  let vs := (List.finRange n).erase v
  let start : VertexSet n := fun _ => false
  have perm := (List.perm_cons_erase (List.mem_finRange v)).trans
    (List.perm_append_comm (l₁ := [v]) (l₂ := vs))
  let raw := fun (G : Family n) x => cubeSum 3 91 (fun s => (G s).toNat) [v] x
  have localEq (x : VertexSet n) (_ : x v = false) :
      91*raw F x = 88*raw (fun s => F (pin v false s)) x + 3*raw (fun s => F (pin v true s)) x := by
    have off : pin v false x = x := by funext w;simp [pin];grind
    have on : pin v true x = insertVertex v x := by
      funext w;by_cases eq : w = v
      · simp [pin,insertVertex,eq]
      · simp [pin,insertVertex,eq,beq_eq_false_iff_ne.mpr eq]
    have both (bit : Bool) : pin v bit (insertVertex v x) = pin v bit x := by
      funext w;by_cases eq : w = v
      · simp [pin,eq]
      · simp [pin,insertVertex,eq,beq_eq_false_iff_ne.mpr eq]
    simp [raw,cubeSum,both,off,on]
    omega
  have rawEq : 91*familyWeight F 3 91 =
      88*familyWeight (fun s => F (pin v false s)) 3 91 + 3*familyWeight (fun s => F (pin v true s)) 3 91 := by
    simp only [section_decomposition _ 3 91 _ _ perm,cubeSum_scale]
    rw [cubeSum_add]
    apply cubeSum_congr_at (P := fun x => x v = false) _ _ rfl
    · intro w hw x hx
      have ne := ((List.nodup_finRange n).mem_erase_iff.mp hw).1
      simp [insertVertex,beq_eq_false_iff_ne.mpr (Ne.symm ne),hx]
    · intro x hx
      simpa only [raw,cubeSum_scale] using localEq x hx
  have cast := congrArg (fun k : Nat => (k : Rat)) rawEq
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at cast
  unfold density frac
  simp only [Rat.div_def]
  grind

private theorem cross_density_91 (G D : Family n) (up : IsUpset D) (cross : CrossIntersecting G D) :
    density D 3 91 ≤ (1-density G 3 91)^101 := by
  have bound := intersection_product_bound D G up 101 (by decide +kernel : 3 ≤ 91)
    (by decide +kernel : 0 < 91) (by decide +kernel : 3 ≤ 91) (by decide +kernel : 0 < 91)
    (by decide +kernel) (by have := complement_coupling G D cross 3 91 (by decide +kernel);omega)
  unfold density
  rw [← frac_complement _ _ (familyWeight_le _ _ _ (by decide +kernel)) (Nat.pow_pos (by decide +kernel)),
    ← frac_pow _ _ _ (Nat.pow_pos (by decide +kernel)),frac_le (Nat.pow_pos (by decide +kernel))
      (Nat.pow_pos (Nat.pow_pos (by decide +kernel)))]
  simpa only [Nat.mul_comm] using bound

private def unionFam (X Y : Family n) : Family n := fun x => X x || Y x

private theorem union_density_le (X Y : Family n) : density (unionFam X Y) 3 91 ≤ density X 3 91 + density Y 3 91 := by
  unfold density
  rw [← frac_add,frac_le (Nat.pow_pos (by decide +kernel)) (Nat.pow_pos (by decide +kernel))]
  apply Nat.mul_le_mul_right
  unfold familyWeight
  rw [cubeSum_add]
  apply cubeSum_mono
  intro x;unfold unionFam;cases X x <;> cases Y x <;> decide +kernel

private theorem restore_91 (F : Family n) (hi : FamilyTIntersecting F 3) (up : IsUpset F) (B : VertexSet n)
    (card : setCard B = 3) (weak : 1164/10000 ≤ density (sectionFamily F B B) 3 91)
    (heavy : 1/(91*90*89/6) ≤ density F 3 91) :
    1239/10000 ≤ density (sectionFamily F B B) 3 91 := by
  let d := density (sectionFamily F B B) 3 91
  let err := errorDensity F B 3 3 91
  have hb := cross_density_91 _ _ (properSections_upset F up B 3) (properSections_cross_full F hi B)
  have ub := frac_bounds (familyWeight_le (sectionFamily F B B) 3 91 (by decide +kernel)) (Nat.pow_pos (by decide +kernel))
  change 0 ≤ d ∧ d ≤ 1 at ub
  have errLe : err ≤ density (properSections F B 3) 3 91 := by
    apply (frac_le (Nat.pow_pos (by decide +kernel : 0 < 91)) (Nat.pow_pos (by decide +kernel : 0 < 91))).mpr
    exact Nat.mul_le_mul_right _ (missingWeight_le_properSections ..)
  have powLe := rat_pow_mono (show 0 ≤ 1-d by grind)
    (show 1-d ≤ 1-1164/10000 by change _ ≤ d at weak;grind) 101
  have final := Rat.le_trans (Rat.le_trans errLe hb) powLe
  have split := density_split F B (by decide +kernel : 3 ≤ 91) (by decide +kernel)
  rw [card] at split
  change density F 3 91 = (3/91 : Rat)^3*d+err at split
  change 1239/10000 ≤ d
  have arith : (1-(1164/10000 : Rat))^101 + (3/91)^3*(1239/10000) < 1/(91*90*89/6) := by decide +kernel
  grind only

private theorem left_singleton_sections (F : Family n) (B : VertexSet n) (i j : Fin n)
    (lt : i < j) (bi : B i = true) (bj : B j = false) :
    let C := swapSet i j B
    let X := isolatedSection F B C
    let Y := isolatedSection F C B
    ∃ z : Rat, z ≤ 1 ∧
      91*density (sectionFamily (shiftFam F i j) B B) 3 91 = 88*density (unionFam X Y) 3 91+3*z ∧
      91*density (sectionFamily F B B) 3 91 = 88*density X 3 91+3*z ∧
      91*density (sectionFamily F C C) 3 91 = 88*density Y 3 91+3*z := by
  let C := swapSet i j B
  let T := fun (p : PairState) (x : VertexSet n) => setPair i j (fillSection B B x) p
  let Z := fun x => F (T (true,true) x)
  have ne := Fin.ne_of_lt lt
  have neq := Ne.symm ne
  have ci : C i = false := by simp [C,swapSet,setPair,bj]
  have cj : C j = true := by simp [C,swapSet,setPair,neq,bi]
  have pinB (z : Bool) (x : VertexSet n) : fillSection B B (pin j z x) = T (true,z) x := by
    funext w
    by_cases wi : w = i <;> by_cases wj : w = j <;> simp [T,pin,setPair,fillSection,wi,wj,bi,bj,neq]
  have pinC (z : Bool) (x : VertexSet n) : fillSection C C (pin i z x) = T (z,true) x := by
    funext w
    by_cases wi : w = i <;> by_cases wj : w = j <;>
      simp [T,pin,setPair,fillSection,wi,wj,bi,bj,C,swapSet,neq]
  have isoB (x : VertexSet n) : (fun w => B w || (!C w && x w)) = T (true,false) x := by
    funext w
    by_cases wi : w = i <;> by_cases wj : w = j <;> cases bw : B w <;>
      simp_all [T,setPair,fillSection,C,swapSet]
  have isoC (x : VertexSet n) : (fun w => C w || (!B w && x w)) = T (false,true) x := by
    funext w
    by_cases wi : w = i <;> by_cases wj : w = j <;> cases bw : B w <;>
      simp_all [T,setPair,fillSection,C,swapSet]
  let table := fun p x => F (T p x)
  have eB (z : Bool) : (fun x => sectionFamily F B B (pin j z x)) = table (true,z) := by
    funext x; simp [sectionFamily,table,pinB]
  have eC (z : Bool) : (fun x => sectionFamily F C C (pin i z x)) = table (z,true) := by
    funext x; simp [sectionFamily,table,pinC]
  have eX : isolatedSection F B C = table (true,false) := by funext x; simp [isolatedSection,table,isoB]
  have eY : isolatedSection F C B = table (false,true) := by funext x; simp [isolatedSection,table,isoC]
  have shifted (z : Bool) : (fun x => sectionFamily (shiftFam F i j) B B (pin j z x)) =
      fun x => sortPair (fun p => table p x) (true,z) := by
    funext x; simp [sectionFamily,pinB,T,shifted_at _ _ _ ne,table]
  refine ⟨density Z 3 91,(frac_bounds (familyWeight_le Z 3 91 (by decide +kernel)) (Nat.pow_pos (by decide +kernel))).2,?_⟩
  change _ ∧ _ ∧ 91*density (sectionFamily F C C) 3 91 = 88*density (isolatedSection F C B) 3 91 + 3*density Z 3 91
  rw [eX,eY]
  have split := split_one_91 (sectionFamily (shiftFam F i j) B B) j
  rw [shifted false,shifted true] at split
  have lhs : (fun x => sortPair (fun p => table p x) (true,false)) =
      unionFam (table (true,false)) (table (false,true)) := rfl
  rw [lhs] at split
  exact ⟨split,
    by simpa only [eB] using split_one_91 (sectionFamily F B B) j,
    by simpa only [eC] using split_one_91 (sectionFamily F C C) i⟩

private theorem stable_density (F : Family n) (B : VertexSet n) (i j : Fin n) (lt : i < j)
    (stable : B i = false ∨ B j = true) :
    density (sectionFamily (shiftFam F i j) B B) 3 91 ≤ density (sectionFamily F B B) 3 91 := by
  have ne := Fin.ne_of_lt lt
  by_cases empty : B i = false ∧ B j = false
  · have commute (x : VertexSet n) (p : PairState) :
        fillSection B B (setPair i j x p) = setPair i j (fillSection B B x) p := by
      funext w;by_cases wi : w = i <;> by_cases wj : w = j <;> simp [setPair,fillSection,wi,wj,empty.1,empty.2]
    have eqn : sectionFamily (shiftFam F i j) B B = shiftFam (sectionFamily F B B) i j := by
      funext x
      unfold sectionFamily shiftFam
      simp [commute,pairAt,fillSection,empty.1,empty.2]
    simp [eqn,density,shift_preserves_weight _ _ _ lt]
  · have bj : B j = true := by cases h : B j <;> grind
    unfold density
    apply (frac_le (Nat.pow_pos (by decide +kernel)) (Nat.pow_pos (by decide +kernel))).mpr
    apply Nat.mul_le_mul_right
    apply cubeSum_mono
    intro x
    let u := fillSection B B x
    have uj : u j = true := by simp [u,fillSection,bj]
    change (shiftFam F i j u).toNat ≤ (F u).toNat
    have eqn := setPair_self u i j
    unfold shiftFam
    cases ui : u i <;> simp only [pairAt,ui,uj,sortPair] at eqn ⊢ <;> rw [eqn]
    all_goals first | exact Nat.le_refl _ | (cases F u <;> cases F (setPair i j u (true,false)) <;> simp)

private theorem unshift_91 (F : Family n) (hi : FamilyTIntersecting F 3) (i j : Fin n) (lt : i < j)
    (up : IsUpset F) (B : VertexSet n) (card : setCard B = 3)
    (strong : 1239/10000 ≤ density (sectionFamily (shiftFam F i j) B B) 3 91) :
    ∃ J, setCard J = 3 ∧ 1164/10000 ≤ density (sectionFamily F J J) 3 91 := by
  by_cases stable : B i = false ∨ B j = true
  · exact ⟨B,card,Rat.le_trans (by decide +kernel : (1164/10000 : Rat) ≤ 1239/10000)
      (Rat.le_trans strong (stable_density F B i j lt stable))⟩
  · have bi : B i = true := by cases h : B i <;> grind
    have bj : B j = false := by cases h : B j <;> grind
    let C := swapSet i j B
    have ccard : setCard C = 3 := (swapSet_card B i j (Fin.ne_of_lt lt)).trans card
    have diff : B ≠ C := by intro eq;have h := congrFun eq i;simp [C,swapSet,setPair,bj,bi] at h
    let X := isolatedSection F B C
    let Y := isolatedSection F C B
    have cross := isolated_cross F hi card ccard diff
    obtain ⟨z,zle,shifted,orig₁,orig₂⟩ := left_singleton_sections F B i j lt bi bj
    let x := density X 3 91
    let y := density Y 3 91
    have union := union_density_le X Y
    change _ ≤ x+y at union
    change 91*_ = 88*density (unionFam X Y) 3 91+3*z at shifted
    change 91*_ = 88*x+3*z at orig₁
    change 91*_ = 88*y+3*z at orig₂
    have bound (G D : Family n) (upD : IsUpset D) (cr : CrossIntersecting G D)
        (h : 47/1000 ≤ density G 3 91) : density D 3 91 ≤ (1-47/1000)^101 := by
      have range := (frac_bounds (familyWeight_le G 3 91 (by decide +kernel)) (Nat.pow_pos (by decide +kernel))).2
      change density G 3 91 ≤ 1 at range
      exact Rat.le_trans (cross_density_91 G D upD cr) (rat_pow_mono (by grind) (by grind) 101)
    have arith : (1164/10000 : Rat) ≤ 1239/10000 - (1-3/91)*(1-47/1000)^101 := bootstrap_91_arithmetic.2.2.2.1
    by_cases dom : y ≤ x
    · have big : 47/1000 ≤ x := by grind only
      have tiny := bound X Y (isolated_up up C B) cross big
      change y ≤ _ at tiny
      exact ⟨B,card,by grind only⟩
    · have big : 47/1000 ≤ y := by grind only
      have tiny := bound Y X (isolated_up up B C) (by
        intro s u hs hu;obtain ⟨w,h₁,h₂⟩ := cross u s hu hs;exact ⟨w,h₂,h₁⟩) big
      change x ≤ _ at tiny
      exact ⟨C,ccard,by grind only⟩

private theorem shifted_91 (F : Family n) (hi : FamilyTIntersecting F 3) (closed : FullyShifted F)
    (hn : 3 ≤ n) (heavy : 1/(91*90*89/6) ≤ density F 3 91) :
    1239/10000 ≤ density (sectionFamily F (initialCore n 3) (initialCore n 3)) 3 91 := by
  let B := initialCore n 3
  let d := density (sectionFamily F B B) 3 91
  let err := errorDensity F B 3 3 91
  have h := shifted_error F hi closed hn (by decide +kernel : 0 < 3) (by decide +kernel : 3 < 91)
  change err*(1-3/91)^3 ≤ (3/91)^3*(1-(1-3/91)^3) at h
  have split := density_split F B (by decide +kernel : 3 ≤ 91) (by decide +kernel)
  rw [initial_card hn] at split
  change density F 3 91 = (3/91)^3*d+err at split
  change 1239/10000 ≤ d
  grind only

private theorem heavy_core_91 (F : Family n) (hi : FamilyTIntersecting F 3) (up : IsUpset F)
    (heavy : 1/(91*90*89/6) ≤ density F 3 91) :
    ∃ B, setCard B = 3 ∧ 1239/10000 ≤ density (sectionFamily F B B) 3 91 := by
  obtain ⟨steps,legal,closed⟩ := exists_fully_shifted F
  induction steps generalizing F with
  | nil =>
    have hn := heavy_has_vertices F hi (by decide +kernel : 3 ≤ 91) (by grind only : 0 < density F 3 91)
    exact ⟨initialCore n 3,initial_card hn,shifted_91 F hi closed hn heavy⟩
  | cons ij steps ih =>
    obtain ⟨i,j⟩ := ij
    have lt := legal (i,j) (List.mem_cons_self ..)
    let G := shiftFam F i j
    have eqn : density G 3 91 = density F 3 91 := by simp [G,density,shift_preserves_weight _ _ _ lt]
    obtain ⟨B,card,hB⟩ := ih G (shift_preserves_t_intersection F hi _ _ lt)
      (shift_preserves_upset F up _ _) (by rwa [eqn]) (fun x hx => legal x (List.mem_cons_of_mem _ hx)) closed
    obtain ⟨J,cardJ,weak⟩ := unshift_91 F hi i j lt up B card hB
    exact ⟨J,cardJ,restore_91 F hi up J cardJ weak heavy⟩

private theorem threshold_91 {F : Family n} (mass : 91^n ≤ familyWeight F 3 91 * 121485) :
    1/(91*90*89/6) ≤ density F 3 91 := by
  have hh := (frac_le (x := 1) (y := 121485) (by decide +kernel) (Nat.pow_pos (by decide +kernel : 0 < 91))).mpr
    (by simpa using mass : 1*91^n ≤ familyWeight F 3 91*121485)
  rw [show frac 1 121485 = 1/(91*90*89/6) by decide +kernel] at hh
  exact hh

theorem core_3_91 (F : Family n) (hi : FamilyTIntersecting F 3) (up : IsUpset F)
    (mass : 91^n ≤ familyWeight F 3 91 * paletteChoose 91 3) :
    ∃ B : VertexSet n, setCard B = 3 ∧
      sectionWeight F B 3 91 * 10000 ≥ 1239 * 91^(n-3) := by
  rw [paletteChoose_91_3] at mass
  obtain ⟨B,card,hh⟩ := heavy_core_91 F hi up (threshold_91 mass)
  have hn : 3 ≤ n := card ▸ (by simpa [setCard] using List.countP_le_length (l := List.finRange n) (p := B) : setCard B ≤ n)
  refine ⟨B,card,?_⟩
  change frac 1239 10000 ≤ _ at hh
  have h := (frac_le (by decide +kernel : 0 < 10000) (Nat.pow_pos (by decide +kernel : 0 < 91))).mp hh
  rw [full_section_weight _ _ _ _ (by decide +kernel),card] at h
  have pw : 91^n = 91^(n-3)*91^3 := by rw [← Nat.pow_add,Nat.sub_add_cancel hn]
  rw [pw] at h
  suffices (1239*91^(n-3))*(91^3) ≤ (sectionWeight F B 3 91*10000)*(91^3) from
    Nat.le_of_mul_le_mul_right this (by decide +kernel)
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem projection_3_88 (F : Family n) (hi : FamilyTIntersecting F 3) (up : IsUpset F)
    (mass : 91^n ≤ familyWeight F 3 91 * 121485) :
    ∃ B : VertexSet n, setCard B = 3 ∧ familyWeight (properSections F B 3) 3 88 * 121485 < 88^n := by
  obtain ⟨B,card,hh⟩ := heavy_core_91 F hi up (threshold_91 mass)
  refine ⟨B,card,?_⟩
  have h := proper_density_bound F hi up B 100 (by decide +kernel : 3 ≤ 91) (by decide +kernel)
    (by decide +kernel : 3 ≤ 88) (by decide +kernel) (by decide +kernel)
  let d := density (sectionFamily F B B) 3 91
  have bound := (frac_bounds (familyWeight_le (sectionFamily F B B) 3 91 (by decide +kernel))
    (Nat.pow_pos (by decide +kernel))).2
  change d ≤ 1 at bound
  change 1239/10000 ≤ d at hh
  have power := rat_pow_mono (show 0 ≤ 1-d by grind) (show 1-d ≤ 1-1164/10000 by grind) 100
  have strict : (1-(1164/10000 : Rat))^100 < frac 1 121485 := by decide +kernel
  have low := Rat.le_trans h power
  apply Nat.lt_of_not_ge
  intro large
  have reverse := (frac_le (x := 1) (y := 121485) (z := familyWeight (properSections F B 3) 3 88)
    (by decide +kernel) (Nat.pow_pos (by decide +kernel : 0 < 88))).mpr (by simpa using large)
  change frac 1 121485 ≤ density (properSections F B 3) 3 88 at reverse
  grind only

end HypergraphColoring
