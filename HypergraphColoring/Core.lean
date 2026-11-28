import Std

namespace HypergraphColoring

/-- An extensional family on a finite ground set, queried on duplicate-free enumerations. -/
structure Hypergraph (n : Nat) where
  edge : List (Fin n) → Prop
  perm : ∀ {a b}, a.Perm b → edge a → edge b
  nodup : ∀ {a}, edge a → a.Nodup

/-- A set-family on the finite vertex type induces this list representation. -/
def Hypergraph.ofFamily (F : (Fin n → Prop) → Prop) : Hypergraph n where
  edge e := e.Nodup ∧ F (fun v => v ∈ e)
  perm p h := ⟨p.nodup_iff.mp h.1, (show (fun v => v ∈ _) = (fun v => v ∈ _) from
    funext (fun _ => propext p.mem_iff)) ▸ h.2⟩
  nodup h := h.1

def Hypergraph.toFamily (H : Hypergraph n) (s : Fin n → Prop) :=
  ∃ e, H.edge e ∧ ∀ v, s v ↔ v ∈ e

theorem set_family_iff (H : Hypergraph n) (e : List (Fin n)) :
    (Hypergraph.ofFamily H.toFamily).edge e ↔ H.edge e := by
  constructor
  · rintro ⟨nd,f,hf,eq⟩
    apply H.perm _ hf
    exact (List.perm_ext_iff_of_nodup (H.nodup hf) nd).mpr (fun v => (eq v).symm)
  · intro he
    exact ⟨H.nodup he,e,he,fun _ => Iff.rfl⟩

def trace [DecidableEq α] (e s : List α) := e.filter (· ∈ s)

def IsTIntersecting (H : Hypergraph n) (t : Nat) :=
  ∀ e, H.edge e → ∀ f, H.edge f → t ≤ (trace e f).length

/-- Every palette covering the edge has at least the required cardinality. -/
def IsCStrongColoring (H : Hypergraph n) (r : Nat) (c : Fin n → Fin k) :=
  ∀ e, H.edge e → ∀ p : List (Fin k), e.map c ⊆ p → min r e.length ≤ p.length

theorem palette_iff_image (H : Hypergraph n) (r : Nat) (c : Fin n → Fin k) :
    IsCStrongColoring H r c ↔ ∀ e, H.edge e →
      min r e.length ≤ ((List.finRange k).filter (· ∈ e.map c)).length := by
  constructor
  · intro h e he
    apply h e he
    intro x hx
    exact List.mem_filter.mpr ⟨List.mem_finRange _,by simpa only [decide_eq_true_eq] using hx⟩
  · intro h e he p hp
    apply Nat.le_trans (h e he)
    apply List.Nodup.length_le_of_subset ((List.nodup_finRange k).filter _)
    intro x hx
    exact hp (by simpa using (List.mem_filter.mp hx).2)

private def ink (s : List (Fin n)) (hs : s.length ≤ k) (v : Fin n) : Fin (k+1) :=
  if h : v ∈ s then ⟨s.idxOf v, by have := List.idxOf_lt_length_of_mem h; omega⟩ else ⟨k, by omega⟩

private theorem trace_bound (s e : List (Fin n)) (hs : s.length ≤ k) (he : e.Nodup)
    (p : List (Fin (k+1))) (hp : e.map (ink s hs) ⊆ p) :
    (trace e s).length ≤ (p.filter (fun i => i.val < k)).length := by
  let l := trace e s
  have hinj : (l.map (ink s hs)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (he.filter _)
    intro a b ha hb hab eq
    have ha' : a ∈ s := by simpa [l, trace] using (List.mem_filter.mp ha).2
    have hb' : b ∈ s := by simpa [l, trace] using (List.mem_filter.mp hb).2
    have hij : s.idxOf a = s.idxOf b := by simpa [ink, ha', hb'] using congrArg Fin.val eq
    apply hab
    have h₁ := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha')
    have h₂ := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb')
    grind
  rw [← List.length_map (f := ink s hs) (as := trace e s)]
  apply hinj.length_le_of_subset
  intro i hi
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
  obtain ⟨hve,hvs⟩ := List.mem_filter.mp hv
  have h : v ∈ s := by simpa using hvs
  apply List.mem_filter.mpr
  exact ⟨hp (List.mem_map.mpr ⟨v,hve,rfl⟩), by simp [ink,h]; exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem h) hs⟩

/-- One spare color outside the transversal. -/
theorem transversal_colorable (H : Hypergraph n) (s : List (Fin n)) (hs : s.length ≤ k)
    (hit : ∀ e, H.edge e → t ≤ (trace e s).length) :
    ∃ c : Fin n → Fin (k+1), IsCStrongColoring H (t+1) c := by
  refine ⟨ink s hs, ?_⟩
  intro e he p hp
  have hb := trace_bound s e hs (H.nodup he) p hp
  have ht := hit e he
  by_cases hall : ∀ v ∈ e, v ∈ s
  · have hh : (trace e s).length = e.length := List.length_filter_eq_length_iff.mpr (by simpa using hall)
    have := List.length_filter_le (fun i : Fin (k+1) => decide (i.val < k)) p
    omega
  · simp only [Classical.not_forall] at hall
    obtain ⟨v,hv⟩ := hall
    have hve : v ∈ e := by grind
    have hvs : v ∉ s := by grind
    have hm := hp (List.mem_map.mpr ⟨v,hve,rfl⟩)
    have hlt := (List.length_filter_lt_length_iff_exists).mpr
      (show ∃ i ∈ p, ¬(decide (i.val < k)) = true from ⟨ink s hs v,hm,by simp [ink,hvs]⟩)
    omega

theorem small_edge (H : Hypergraph n) (h : IsTIntersecting H 3)
    (s : List (Fin n)) (he : H.edge s) (hs : s.length ≤ 6) :
    ∃ c : Fin n → Fin 7, IsCStrongColoring H 4 c :=
  transversal_colorable H s hs (fun e h' => h e h' s he)

def binom96 : Hypergraph 9 where
  edge e := e.Nodup ∧ e.length = 6
  perm p h := ⟨p.nodup_iff.mp h.1, p.length_eq ▸ h.2⟩
  nodup h := h.1

theorem binom96_intersecting : IsTIntersecting binom96 3 := by
  intro e he f hf
  let d := e.filter (· ∉ f)
  have hd : d.Nodup := he.1.filter _
  have hu : (d ++ f).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨hd,hf.1,?_⟩
    intro a ha b hb
    have hn : a ∉ f := by simpa [d] using (List.mem_filter.mp ha).2
    grind
  have h := hu.length_le_of_subset (l₂ := List.finRange 9) (fun _ _ => List.mem_finRange _)
  have he' := he.2
  have hf' := hf.2
  have hh := List.length_eq_countP_add_countP (fun v => decide (v ∈ f)) (l := e)
  simp [List.countP_eq_length_filter] at hh
  simp [d] at h
  unfold trace
  omega

private def weight (c : Fin 9 → Fin 6) (i : Fin 6) (l : List (Fin 9)) :=
  (l.filter (fun v => c v == i)).length

private theorem total_weight (c : Fin 9 → Fin 6) (l : List (Fin 9)) :
    weight c 0 l + weight c 1 l + weight c 2 l + weight c 3 l + weight c 4 l + weight c 5 l = l.length := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have all : ∀ z : Fin 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
    rcases all (c v) with h|h|h|h|h|h <;>
      simp [weight,h] at * <;> omega

private theorem triple_weight (c : Fin 9 → Fin 6) (i j k : Fin 6)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l : List (Fin 9)) :
    (l.filter (fun v => c v ∈ [i,j,k])).length =
      weight c i l + weight c j l + weight c k l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    by_cases hi : c v = i <;> by_cases hj : c v = j <;> by_cases hk : c v = k <;>
      simp_all [weight] <;> omega

theorem binom_9_6_not_6_colorable (c : Fin 9 → Fin 6) :
    ¬ IsCStrongColoring binom96 4 c := by
  intro good
  let l := List.finRange 9
  let w := fun i => weight c i l
  have total : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 9 := total_weight c l
  have cap (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      w i + w j + w k ≤ 5 := by
    let pool := l.filter (fun v => c v ∈ [i,j,k])
    have eqn : pool.length = w i + w j + w k := triple_weight c i j k hij hik hjk l
    apply Classical.byContradiction
    intro big
    have len : (pool.take 6).length = 6 := by rw [List.length_take]; omega
    have he : binom96.edge (pool.take 6) :=
      ⟨((List.nodup_finRange 9).filter _).sublist (List.take_sublist ..),len⟩
    have h := good _ he [i,j,k] (by
      intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hv)).2)
    simp [len] at h
  have h012 := cap 0 1 2 (by decide) (by decide) (by decide)
  have h013 := cap 0 1 3 (by decide) (by decide) (by decide)
  have h014 := cap 0 1 4 (by decide) (by decide) (by decide)
  have h015 := cap 0 1 5 (by decide) (by decide) (by decide)
  have h023 := cap 0 2 3 (by decide) (by decide) (by decide)
  have h024 := cap 0 2 4 (by decide) (by decide) (by decide)
  have h025 := cap 0 2 5 (by decide) (by decide) (by decide)
  have h034 := cap 0 3 4 (by decide) (by decide) (by decide)
  have h035 := cap 0 3 5 (by decide) (by decide) (by decide)
  have h045 := cap 0 4 5 (by decide) (by decide) (by decide)
  have h123 := cap 1 2 3 (by decide) (by decide) (by decide)
  have h124 := cap 1 2 4 (by decide) (by decide) (by decide)
  have h125 := cap 1 2 5 (by decide) (by decide) (by decide)
  have h134 := cap 1 3 4 (by decide) (by decide) (by decide)
  have h135 := cap 1 3 5 (by decide) (by decide) (by decide)
  have h145 := cap 1 4 5 (by decide) (by decide) (by decide)
  have h234 := cap 2 3 4 (by decide) (by decide) (by decide)
  have h235 := cap 2 3 5 (by decide) (by decide) (by decide)
  have h245 := cap 2 4 5 (by decide) (by decide) (by decide)
  have h345 := cap 3 4 5 (by decide) (by decide) (by decide)
  by_cases h0 : 2 ≤ w 0 <;> by_cases h1 : 2 ≤ w 1 <;>
    by_cases h2 : 2 ≤ w 2 <;> by_cases h3 : 2 ≤ w 3 <;>
    by_cases h4 : 2 ≤ w 4 <;> by_cases h5 : 2 ≤ w 5 <;> omega

private theorem minimal_length {A : List α → Prop} {l : List α} (h : A l) :
    ∃ r, A r ∧ ∀ s, A s → r.length ≤ s.length := by
  suffices ∀ m, ∀ t : List α, t.length = m → A t →
      ∃ r, A r ∧ ∀ s, A s → r.length ≤ s.length by exact this _ l rfl h
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro t ht ha
    by_cases best : ∀ s, A s → t.length ≤ s.length
    · exact ⟨t,ha,best⟩
    · simp only [Classical.not_forall] at best
      obtain ⟨s,hs⟩ := best
      exact ih s.length (by grind) s rfl (by grind)

theorem chi_one_two_le_three (H : Hypergraph n) (h : IsTIntersecting H 1) :
    ∃ c : Fin n → Fin 3, IsCStrongColoring H 2 c := by
  classical
  by_cases existsE : ∃ e, H.edge e
  · obtain ⟨e,he⟩ := existsE
    obtain ⟨s,hs,shortest⟩ := minimal_length he
    cases s with
    | nil => have hm := h [] hs [] hs; simp [trace] at hm
    | cons x s =>
      let c := fun v : Fin n => if v = x then (0 : Fin 3) else if v ∈ s then 1 else 2
      refine ⟨c,?_⟩
      intro e he p hp
      have meet := h e he (x::s) hs
      obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil (trace e (x::s)) (by intro eq; simp [eq] at meet)
      obtain ⟨wIn,wS⟩ := List.mem_filter.mp hw
      have wS' : w = x ∨ w ∈ s := by simpa using wS
      have hwc : c w ∈ p := hp (List.mem_map.mpr ⟨w,wIn,rfl⟩)
      cases p with
      | nil => simp at hwc
      | cons i tail =>
        cases tail with
        | cons j tail => simp; omega
        | nil =>
          have mono (v) (hv : v ∈ e) : c v = i := by simpa using hp (List.mem_map.mpr ⟨v,hv,rfl⟩)
          have hi : i ≠ 2 := by have := mono w wIn; dsimp [c] at this; grind
          have sub : e ⊆ x :: s := by intro v hv; have := mono v hv; dsimp [c] at this; grind
          have xin : x ∈ e := by
            apply Classical.byContradiction
            intro hn
            have ss : e ⊆ s := by intro v hv; have := sub hv; grind
            have := (H.nodup he).length_le_of_subset ss
            have := shortest e he
            simp at this
            omega
          have hi0 : i = 0 := by simpa [c] using (mono x xin).symm
          have only : e ⊆ [x] := by intro v hv; have := mono v hv; dsimp [c] at this; grind
          have := (H.nodup he).length_le_of_subset only
          simp at this ⊢
          omega
  · exact ⟨fun _ => 0, fun e he => False.elim (existsE ⟨e,he⟩)⟩

#print axioms chi_one_two_le_three

/-- Two families requiring opposite colors. A shortest left edge minus one point
hits every right edge and contains no left edge. -/
theorem split_residuals {A B : List (Fin n) → Prop}
    (nonemptyA : ∀ r, A r → r ≠ []) (nonemptyB : ∀ r, B r → r ≠ [])
    (cross : ∀ r, A r → ∀ s, B s → 2 ≤ (trace r s).length)
    (simple : ∀ r, A r → r.Nodup) :
    ∃ red : Fin n → Prop, (∀ r, A r → ∃ v ∈ r, ¬red v) ∧
      (∀ s, B s → ∃ v ∈ s, red v) := by
  classical
  by_cases existsA : ∃ r, A r
  · obtain ⟨r,hr⟩ := existsA
    obtain ⟨r,hr,hm⟩ := minimal_length hr
    cases r with
    | nil => exact False.elim (nonemptyA [] hr rfl)
    | cons x r =>
      refine ⟨(· ∈ r), ?_, ?_⟩
      · intro t ht
        apply Classical.byContradiction
        intro neg
        have sub : t ⊆ r := by grind
        have := (simple t ht).length_le_of_subset sub
        have := hm t ht
        simp at this
        omega
      · intro s hs
        have h := cross _ hr s hs
        apply Classical.byContradiction
        intro neg
        have empty : trace r s = [] := List.filter_eq_nil_iff.mpr (by grind)
        unfold trace at empty h
        rw [List.filter_cons] at h
        split at h <;> simp [empty] at h
  · refine ⟨fun _ => True, by grind, ?_⟩
    intro s hs
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (nonemptyB s hs)
    exact ⟨v,hv,trivial⟩

/-- A tight palette covers the anchor trace but has too few colors for the edge. -/
def TightPalette (s e : List (Fin n)) (pre : Fin n → Fin 7) (p : List (Fin 7)) :=
  (trace e s).map pre ⊆ p ∧ p.length < min 4 e.length

def residual (s e : List (Fin n)) := e.filter (· ∉ s)

/-- Seven-color extension with two reusable outside colors. For a rainbow
seven-point 3-transversal the only tight palettes are its three-color traces. -/
theorem two_color_extension (H : Hypergraph n) (s : List (Fin n))
    (pre : Fin n → Fin 7) (a b : Fin 7)
    (outside : ∀ e, H.edge e → ∀ p, TightPalette s e pre p → residual s e ≠ [])
    (apart : ∀ e, H.edge e → ∀ p, TightPalette s e pre p → a ∈ p → b ∉ p)
    (cross : ∀ e, H.edge e → ∀ p, TightPalette s e pre p → a ∈ p →
      ∀ f, H.edge f → ∀ q, TightPalette s f pre q → b ∈ q →
      2 ≤ (trace (residual s e) (residual s f)).length) :
    ∃ c : Fin n → Fin 7, IsCStrongColoring H 4 c ∧ ∀ v ∈ s, c v = pre v := by
  classical
  let family := fun (i : Fin 7) (r : List (Fin n)) =>
    ∃ e, H.edge e ∧ r = residual s e ∧ ∃ p, TightPalette s e pre p ∧ i ∈ p
  have ne (i r) (h : family i r) : r ≠ [] := by
    obtain ⟨e,he,rfl,p,hp,_⟩ := h
    exact outside e he p hp
  obtain ⟨red,left,right⟩ := split_residuals (ne a) (ne b) (by
    rintro _ ⟨e,he,rfl,p,hp,ha⟩ _ ⟨f,hf,rfl,q,hq,hb⟩
    exact cross e he p hp ha f hf q hq hb) (by
    rintro _ ⟨e,he,rfl,_⟩
    exact (H.nodup he).filter _)
  let c := fun v => if v ∈ s then pre v else if red v then a else b
  refine ⟨c,?_,fun v hv => by simp [c,hv]⟩
  intro e he p hp
  apply Classical.byContradiction
  intro h
  have tight : TightPalette s e pre p := by
    refine ⟨?_,by omega⟩
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    have hv' : v ∈ s := of_decide_eq_true (List.mem_filter.mp hv).2
    simpa [c,hv'] using hp (List.mem_map.mpr ⟨v,(List.mem_filter.mp hv).1,rfl⟩)
  have hout (v) (hv : v ∈ residual s e) : (if red v then a else b) ∈ p := by
    have hv' : v ∉ s := of_decide_eq_true (List.mem_filter.mp hv).2
    simpa [c,hv'] using hp (List.mem_map.mpr ⟨v,(List.mem_filter.mp hv).1,rfl⟩)
  by_cases ha : a ∈ p
  · obtain ⟨v,hv,hr⟩ := left _ ⟨e,he,rfl,p,tight,ha⟩
    exact apart e he p tight ha (by simpa [hr] using hout v hv)
  · by_cases hb : b ∈ p
    · obtain ⟨v,hv,hr⟩ := right _ ⟨e,he,rfl,p,tight,hb⟩
      exact ha (by simpa [hr] using hout v hv)
    · have ne' := outside e he p tight
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ ne'
      have := hout v hv
      split at this <;> contradiction

private def pos (l : List (Fin n)) (bound : l.length ≤ 19) (covers : ∀ v, v ∈ l)
    (v : Fin n) : Fin 19 := ⟨l.idxOf v, by have := List.idxOf_lt_length_of_mem (covers v); omega⟩

private theorem pos_inj (l : List (Fin n)) (bound covers) {v w}
    (h : pos l bound covers v = pos l bound covers w) : v = w := by
  have hi : l.idxOf v = l.idxOf w := congrArg Fin.val h
  have := List.getElem_idxOf (List.idxOf_lt_length_of_mem (covers v))
  have := List.getElem_idxOf (List.idxOf_lt_length_of_mem (covers w))
  grind

private def slots := List.finRange 19
private def template (row : List (Fin 7)) (i : Fin 19) := row[i.val]?.getD 6
private def available (row : List (Fin 7)) (a b c : Fin 7) :=
  slots.filter (fun i => template row i ∈ [a,b,c])

private theorem cover_three (p : List (Fin 7)) (h : p.length ≤ 3) :
    ∃ a b c : Fin 7, p ⊆ [a,b,c] := by
  cases p with
  | nil => exact ⟨0,0,0, by simp⟩
  | cons a t =>
    cases t with
    | nil => exact ⟨a,0,0, by simp⟩
    | cons b t =>
      cases t with
      | nil => exact ⟨a,b,0, by simp⟩
      | cons c t =>
        have : t = [] := by simpa using h
        subst t
        exact ⟨a,b,c, List.Subset.refl _⟩

private theorem bad_pool (H : Hypergraph n) (row : List (Fin 7)) (j : Fin n → Fin 19)
    (bad : ¬IsCStrongColoring H 4 (fun v => template row (j v))) :
    ∃ e, H.edge e ∧ ∃ a b c, e.map j ⊆ available row a b c := by
  unfold IsCStrongColoring at bad
  simp only [Classical.not_forall] at bad
  obtain ⟨e,he,p,hp,h⟩ := bad
  obtain ⟨a,b,c,hp'⟩ := cover_three p (by omega)
  refine ⟨e,he,a,b,c,?_⟩
  intro i hi
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
  exact List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (hp' (hp (List.mem_map.mpr ⟨v,hv,rfl⟩)))⟩

private theorem card_le_slots (j : Fin n → Fin 19) (inj : ∀ {v w}, j v = j w → v = w)
    (l : List (Fin n)) (hl : l.Nodup) (pool : List (Fin 19)) (h : l.map j ⊆ pool) :
    l.length ≤ pool.length := by
  rw [← List.length_map (f := j) (as := l)]
  apply List.Nodup.length_le_of_subset _ h
  exact List.pairwise_map.mpr (hl.imp (fun h' eq => h' (inj eq)))

private theorem trace_le_slots (j : Fin n → Fin 19) (inj : ∀ {v w}, j v = j w → v = w)
    (e t : List (Fin n)) (he : e.Nodup) (pool : List (Fin 19)) (h : e.map j ⊆ pool)
    (zone : Fin 19 → Bool) (hz : ∀ v ∈ t, zone (j v) = true) :
    (trace e t).length ≤ (pool.filter zone).length := by
  apply card_le_slots j inj _ (he.filter _) _
  intro i hi
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
  obtain ⟨hv,ht⟩ := List.mem_filter.mp hv
  exact List.mem_filter.mpr ⟨h (List.mem_map.mpr ⟨v,hv,rfl⟩),hz v (of_decide_eq_true ht)⟩

private theorem pack (l : List (Fin n)) (hl : l.Nodup) (hn : n ≤ 19) :
    ∃ order : List (Fin n), (∀ v, v ∈ order) ∧ order.length ≤ 19 ∧
      ∀ v ∈ l, order.idxOf v = l.idxOf v := by
  let rest := residual l (List.finRange n)
  let order := l ++ rest
  have nd : order.Nodup := List.pairwise_append.mpr ⟨hl,(List.nodup_finRange n).filter _,by
    intro x hx y hy eq
    exact (of_decide_eq_true (List.mem_filter.mp hy).2) (eq ▸ hx)⟩
  refine ⟨order,?_,?_,?_⟩
  · intro v
    by_cases hv : v ∈ l <;> simp [order,rest,residual,hv]
  · have h := nd.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
    simpa using Nat.le_trans h (by simpa using hn : (List.finRange n).length ≤ 19)
  · intro v hv
    simp [order,List.idxOf_append,hv]


private def localSlot (l : List (Fin n)) (hl : l.length ≤ 14) (v : Fin n) : Fin 19 :=
  if h : v ∈ l then ⟨l.idxOf v,by have := List.idxOf_lt_length_of_mem h; omega⟩ else 14

private theorem local_bound (l : List (Fin n)) (hl : l.length ≤ 14) (r : List (Fin n))
    (nd : r.Nodup) (inside : r ⊆ l) (p : List (Fin 19)) (hp : r.map (localSlot l hl) ⊆ p) :
    r.length ≤ p.length := by
  rw [← List.length_map (f := localSlot l hl) (as := r)]
  apply List.Nodup.length_le_of_subset _ hp
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ nd
  intro v w hv hw hne eq
  have hv' := inside hv
  have hw' := inside hw
  have hi : l.idxOf v = l.idxOf w := by simpa [localSlot,hv',hw'] using congrArg Fin.val eq
  have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv')
  have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hw')
  grind

private def localRow : List (Fin 7) := [0,1,2,0,1,2,3,3,4,4,5,5,6,6,6]
private def localRow83 : List (Fin 7) := [0,1,2,0,1,2,3,3,3,4,4,5,5,6,6]
private def localRow84 : List (Fin 7) := [0,1,2,3,0,1,2,3,4,4,4,5,6,6,6]

private def localRow74 : List (Fin 7) := [0,1,2,3,0,1,2,4,4,5,5]
private def localRow94 : List (Fin 7) := [0,1,2,3,0,1,2,3,4,4,5,5,5,5]
private def maxDonor (m : Nat) := if m = 9 then 9 else 8

private def rowFor (m r : Nat) := if m = 7 then (if r = 3 then localRow else localRow74)
  else if m = 9 then localRow94 else if r = 3 then localRow83 else localRow84
private def anchorZone (m : Nat) (i : Fin 19) : Bool := i.val < m
private def donor (m r : Nat) (i : Fin 19) : Bool := i.val < r || (m ≤ i.val && i.val < m + (maxDonor m-r))

private def ValidTemplate (m r : Nat) := ∀ a b c : Fin 7,
    let pool := available (rowFor m r) a b c
    (14 ∉ pool ∧ pool.length < m) ∨ (pool.filter (anchorZone m)).length ≤ 2 ∨
      (pool.filter (donor m r)).length ≤ 2

set_option maxRecDepth 10000 in
private theorem local_cap : ValidTemplate 7 3 ∧ ValidTemplate 8 3 ∧ ValidTemplate 8 4 := by unfold ValidTemplate; decide +kernel

set_option maxRecDepth 10000 in
private theorem extra_cap : ValidTemplate 7 4 ∧ ValidTemplate 9 4 := by unfold ValidTemplate; decide +kernel

private theorem local_trace (l e s : List (Fin n)) (hl : l.length ≤ 14) (nd : e.Nodup)
    (inc : s ⊆ l) (pool : List (Fin 19)) (zone : Fin 19 → Bool)
    (hz : ∀ v ∈ s, zone (localSlot l hl v) = true) (hp : e.map (localSlot l hl) ⊆ pool) :
    (trace e s).length ≤ (pool.filter zone).length := by
  apply local_bound l hl _ (nd.filter _) (fun _ hv => inc (of_decide_eq_true (List.mem_filter.mp hv).2))
  intro i hi
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
  obtain ⟨hv,hs⟩ := List.mem_filter.mp hv
  exact List.mem_filter.mpr ⟨hp (List.mem_map.mpr ⟨v,hv,rfl⟩),hz v (of_decide_eq_true hs)⟩

/-- A seven-point 3-transversal and a short edge with a tight trace. -/
private theorem apply_local_template (H : Hypergraph n) (s : List (Fin n)) (ds : s.Nodup)
    (hit : ∀ e, H.edge e → 3 ≤ (trace e s).length) (f : List (Fin n)) (hf : H.edge f)
    (cross : ∀ e, H.edge e → 3 ≤ (trace e f).length) (lf : f.length ≤ maxDonor s.length)
    (big : ∀ e, H.edge e → s.length ≤ e.length)
    (fits : s.length + (maxDonor s.length - (trace f s).length) ≤ 14)
    (valid : ValidTemplate s.length (trace f s).length) :
    ∃ c : Fin n → Fin 7, IsCStrongColoring H 4 c := by
  classical
  apply Classical.byContradiction
  intro none
  let t := trace f s
  let x := residual f s
  let y := residual s f
  let l := (t ++ x) ++ y
  have mt (v) : v ∈ t ↔ v ∈ f ∧ v ∈ s := by simp [t,trace]
  have mx (v) : v ∈ x ↔ v ∈ s ∧ v ∉ f := by simp [x,residual]
  have my (v) : v ∈ y ↔ v ∈ f ∧ v ∉ s := by simp [y,residual]
  have dx : (t ++ x).Nodup := List.pairwise_append.mpr ⟨(H.nodup hf).filter _,ds.filter _,by grind⟩
  have dy : (t ++ y).Nodup := List.pairwise_append.mpr ⟨(H.nodup hf).filter _,(H.nodup hf).filter _,by grind⟩
  have dt : t.length = (trace f s).length := rfl
  have lx : (t ++ x).length = s.length := by
    have := dx.length_le_of_subset (l₂ := s) (by grind)
    have := ds.length_le_of_subset (l₂ := t ++ x) (by grind)
    omega
  have ly : y.length ≤ maxDonor s.length - t.length := by
    have hy := dy.length_le_of_subset (l₂ := f) (by grind)
    simp only [List.length_append] at hy
    omega
  have hl : l.length ≤ 14 := by simp only [l,List.length_append] at *; omega
  let j := localSlot l hl
  have incS : s ⊆ l := by dsimp [l]; grind
  have incF : f ⊆ l := by dsimp [l]; grind
  have firstZone (v) (hv : v ∈ s) : anchorZone s.length (j v) = true := by
    have htx : v ∈ t ++ x := by grind
    have hi : (j v).val = (t ++ x).idxOf v := by
      have hi : (j v).val = l.idxOf v := by simp [j,localSlot,incS hv]
      rw [hi,List.idxOf_append,ite_eq_left (by simp [htx])]
    have := List.idxOf_lt_length_of_mem htx
    simpa [anchorZone] using (show (j v).val < s.length by omega)
  have donorZone (v) (hv : v ∈ f) : donor s.length t.length (j v) = true := by
    have hi : (j v).val = l.idxOf v := by simp [j,localSlot,incF hv]
    by_cases hs : v ∈ s
    · have ht := (mt v).mpr ⟨hv,hs⟩
      have htx := List.mem_append_left x ht
      simp only [l,List.idxOf_append,htx,ht,ite_true] at hi
      have := List.idxOf_lt_length_of_mem ht
      have hh : (j v).val < t.length := by omega
      simp [donor,hh]
    · have hy := (my v).mpr ⟨hv,hs⟩
      have htx : v ∉ t ++ x := by grind
      simp only [l,List.idxOf_append,htx,ite_false] at hi
      have := List.idxOf_lt_length_of_mem hy
      have hh : s.length ≤ (j v).val := by omega
      have hi' : (j v).val < s.length + (maxDonor s.length - t.length) := by omega
      simp [donor,hh,hi']
  obtain ⟨e,he,a,b,c,hp⟩ := bad_pool H (rowFor s.length t.length) j (fun hc => none ⟨_,hc⟩)
  change ValidTemplate s.length t.length at valid
  rcases valid a b c with ⟨noOut,cap⟩|cap|cap
  · have inside : e ⊆ l := by
      intro v hv
      by_cases hi : v ∈ l
      · exact hi
      · exact False.elim (noOut (by simpa [j,localSlot,hi] using hp (List.mem_map.mpr ⟨v,hv,rfl⟩)))
    have := local_bound l hl e (H.nodup he) inside _ hp
    have := big e he
    omega
  · have := local_trace l e s hl (H.nodup he) incS _ (anchorZone s.length) firstZone hp
    have := hit e he
    omega
  · have := local_trace l e f hl (H.nodup he) incF _ (donor s.length t.length) donorZone hp
    have := cross e he
    omega

theorem short_donor (H : Hypergraph n) (h : IsTIntersecting H 3)
    (s : List (Fin n)) (ds : s.Nodup) (ls : s.length = 7)
    (hit : ∀ e, H.edge e → 3 ≤ (trace e s).length)
    (f : List (Fin n)) (hf : H.edge f) (lf : f.length ≤ 8) (tight : (trace f s).length = 3) :
    ∃ c : Fin n → Fin 7, IsCStrongColoring H 4 c := by
  classical
  by_cases small : ∃ e, H.edge e ∧ e.length ≤ 6
  · obtain ⟨e,he,le⟩ := small
    exact small_edge H h e he le
  apply apply_local_template H s ds hit f hf (fun e he => h e he f hf) (by simpa [ls,maxDonor] using lf)
  · intro e he
    have : ¬e.length ≤ 6 := fun hh => small ⟨e,he,hh⟩
    omega
  · simp [ls,tight,maxDonor]
  · simpa [ls,tight] using local_cap.1

private theorem trim_trace (e s : List (Fin n)) (nd : e.Nodup) (d : Nat) :
    (trace e s).length ≤ d + (trace e (s.drop d)).length := by
  have bound := (show (trace e s).Nodup from nd.filter _).length_le_of_subset
    (l₂ := s.take d ++ trace e (s.drop d)) (by
      intro v hv
      obtain ⟨he,hs⟩ := List.mem_filter.mp hv
      have hm : v ∈ s.take d ++ s.drop d := by simpa using of_decide_eq_true hs
      rcases List.mem_append.mp hm with hl|hr
      · exact List.mem_append_left _ hl
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨he,decide_eq_true hr⟩))
  simp only [List.length_append,List.length_take] at bound
  omega

/-- Every possible obstruction at a seven-point transversal has a tight edge
of size at least nine, and all of its tight edges have that size or larger. -/
theorem seven_transversal (H : Hypergraph n) (h : IsTIntersecting H 3)
    (s : List (Fin n)) (ds : s.Nodup) (ls : s.length = 7)
    (hit : ∀ e, H.edge e → 3 ≤ (trace e s).length)
    (short : ∀ e, H.edge e → (trace e s).length = 3 → e.length ≤ 8) :
    ∃ c : Fin n → Fin 7, IsCStrongColoring H 4 c := by
  classical
  by_cases tight : ∃ f, H.edge f ∧ (trace f s).length = 3
  · obtain ⟨f,hf,ht⟩ := tight
    exact short_donor H h s ds ls hit f hf (short f hf ht) ht
  apply transversal_colorable H (s.drop 1) (by simp [ls])
  intro e he
  have := trim_trace e s (H.nodup he) 1
  have := hit e he
  have hn : (trace e s).length ≠ 3 := fun eq => tight ⟨e,he,eq⟩
  omega

/-- Arbitrary ground set, nonuniform edges allowed. -/
theorem rank_at_most_eight (H : Hypergraph n) (h : IsTIntersecting H 3)
    (rank : ∀ e, H.edge e → e.length ≤ 8) :
    ∃ c : Fin n → Fin 7, IsCStrongColoring H 4 c := by
  classical
  by_cases nonempty : ∃ e, H.edge e
  · obtain ⟨e,he⟩ := nonempty
    obtain ⟨s,hs,minimal⟩ := minimal_length he
    by_cases small : s.length ≤ 6
    · exact small_edge H h s hs small
    have le := rank s hs
    have hit (f) (hf : H.edge f) := h f hf s hs
    by_cases seven : s.length = 7
    · exact seven_transversal H h s (H.nodup hs) seven hit (fun e he _ => rank e he)
    have eight : s.length = 8 := by omega
    by_cases tight : ∃ f, H.edge f ∧ (trace f s).length ≤ 4
    · obtain ⟨f,hf,ht⟩ := tight
      have lo := hit f hf
      apply apply_local_template H s (H.nodup hs) hit f hf (fun e he => h e he f hf)
        (by simpa [eight,maxDonor] using rank f hf) minimal (by simp [eight,maxDonor]; omega)
      rcases (show (trace f s).length = 3 ∨ (trace f s).length = 4 by omega) with eq|eq
      · simpa [eight,eq] using local_cap.2.1
      · simpa [eight,eq] using local_cap.2.2
    · apply transversal_colorable H (s.drop 2) (by simp [eight])
      intro e he
      have := trim_trace e s (H.nodup he) 2
      have hn : ¬(trace e s).length ≤ 4 := fun hl => tight ⟨e,he,hl⟩
      omega
  · exact ⟨fun _ => 0, fun e he => False.elim (nonempty ⟨e,he⟩)⟩

/-- It suffices that every edge contain an edge of size at most eight. -/
theorem short_subedges (H : Hypergraph n) (h : IsTIntersecting H 3)
    (sub : ∀ e, H.edge e → ∃ s, H.edge s ∧ s ⊆ e ∧ s.length ≤ 8) :
    ∃ c : Fin n → Fin 7, IsCStrongColoring H 4 c := by
  classical
  by_cases small : ∃ s, H.edge s ∧ s.length ≤ 6
  · obtain ⟨s,hs,ls⟩ := small
    exact small_edge H h s hs ls
  let K : Hypergraph n := {
    edge := fun e => H.edge e ∧ e.length ≤ 8
    perm := fun p he => ⟨H.perm p he.1,p.length_eq ▸ he.2⟩
    nodup := fun he => H.nodup he.1 }
  obtain ⟨c,good⟩ := rank_at_most_eight K (fun e he f hf => h e he.1 f hf.1) (fun _ he => he.2)
  refine ⟨c,?_⟩
  intro e he p hp
  obtain ⟨s,hs,inc,ls⟩ := sub e he
  have lb : ¬s.length ≤ 6 := fun hh => small ⟨s,hs,hh⟩
  have hc := good s ⟨hs,ls⟩ p (fun _ hv => hp (List.map_subset _ inc hv))
  omega

private def balanced : List (Fin 7) := [0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,6,6]

private def trial (m : Nat) : List (Fin 7) :=
  if m = 7 then [0,0,1,1,2,2,3,4,4,4,4,5,5,5,5,6,6,6,6]
  else if m = 8 then [0,0,1,1,2,2,3,3,4,4,4,4,5,5,5,5,6,6,6]
  else [0,0,1,1,2,2,3,3,4,5,5,5,5,5,6,6,6,6,6]

private def TrialWorks (m : Nat) := ∀ a b c : Fin 7,
  let pool := available (trial m) a b c
  pool.length < m ∨ (pool.filter (anchorZone m)).length < 3 ∨
    ((pool.filter (anchorZone m)).length ≤ 4 ∧ pool.length ≤ maxDonor m ∧
      (m = 9 → (pool.filter (fun i => !(anchorZone m i))).length ≤ 5))

set_option maxRecDepth 10000 in
private theorem trial_caps : TrialWorks 7 ∧ TrialWorks 8 ∧ TrialWorks 9 ∧
    ∀ a b c, (available balanced a b c).length ≤ 9 := by unfold TrialWorks; decide +kernel

/-- Every three-intersecting family on at most nineteen vertices. -/
theorem at_most_nineteen (H : Hypergraph n) (h : IsTIntersecting H 3) (hn : n ≤ 19) :
    ∃ c : Fin n → Fin 7, IsCStrongColoring H 4 c := by
  classical
  apply Classical.byContradiction
  intro none
  have bad (c : Fin n → Fin 7) : ¬IsCStrongColoring H 4 c := fun hc => none ⟨c,hc⟩
  let j₁ (v : Fin n) : Fin 19 := ⟨v.val,by omega⟩
  obtain ⟨e,he,a,b,c,hp⟩ := bad_pool H balanced j₁ (bad _)
  have cap := trial_caps.2.2.2 a b c
  have card := card_le_slots j₁ (fun eq => Fin.ext (congrArg (fun i : Fin 19 => i.val) eq)) e (H.nodup he) _ hp
  obtain ⟨s,hs,minimal⟩ := minimal_length he
  have mHi : s.length ≤ 9 := by have := minimal e he; omega
  have mLo : 7 ≤ s.length := by
    by_cases small : s.length ≤ 6
    · exact False.elim (none (small_edge H h s hs small))
    · omega
  obtain ⟨order,cover,bound,offset⟩ := pack s (H.nodup hs) hn
  let j := pos order bound cover
  have inj : ∀ {v w}, j v = j w → v = w := fun eq => pos_inj _ _ _ eq
  have zone (v) (hv : v ∈ s) : anchorZone s.length (j v) = true := by
    have hi : (j v).val = s.idxOf v := offset v hv
    simpa [anchorZone,hi] using List.idxOf_lt_length_of_mem hv
  have out (v) (hv : v ∉ s) : (!(anchorZone s.length (j v))) = true := by
    have hn' : ¬ (j v).val < s.length := by
      intro hh
      let w := s[(j v).val]
      have hw : w ∈ s := List.getElem_mem ..
      have hi : (j w).val = s.idxOf w := offset w hw
      have eq : s.idxOf w = (j v).val := (H.nodup hs).idxOf_getElem _ hh
      exact hv ((inj (Fin.ext (hi.trans eq))) ▸ hw)
    simp [anchorZone,hn']
  obtain ⟨f,hf,a,b,c,hp⟩ := bad_pool H (trial s.length) j (bad _)
  have lc := card_le_slots j inj f (H.nodup hf) _ hp
  have tc := trace_le_slots j inj f s (H.nodup hf) _ hp _ zone
  have rc : (residual s f).length ≤
      ((available (trial s.length) a b c).filter (fun i => !(anchorZone s.length i))).length := by
    apply card_le_slots j inj _ ((H.nodup hf).filter _) _
    intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hv,hs'⟩ := List.mem_filter.mp hv
    exact List.mem_filter.mpr ⟨hp (List.mem_map.mpr ⟨v,hv,rfl⟩),out v (of_decide_eq_true hs')⟩
  have splitLen : f.length = (trace f s).length + (residual s f).length := by
    simpa [trace,residual,List.countP_eq_length_filter] using
      List.length_eq_countP_add_countP (fun v => decide (v ∈ s)) (l := f)
  have mf := minimal f hf
  have hit := h f hf s hs
  have casesM : s.length = 7 ∨ s.length = 8 ∨ s.length = 9 := by omega
  have works : TrialWorks s.length := by
    rcases casesM with hm|hm|hm <;> rw [hm]
    · exact trial_caps.1
    · exact trial_caps.2.1
    · exact trial_caps.2.2.1
  rcases works a b c with small|few|⟨four,lf,rest⟩
  · omega
  · omega
  · apply none
    apply apply_local_template H s (H.nodup hs) (fun e he => h e he s hs) f hf
      (fun e he => h e he f hf) (by omega) minimal
    · rcases casesM with hm|hm|hm <;> simp [hm,maxDonor] <;> omega
    · have rt : (trace f s).length = 3 ∨ (trace f s).length = 4 := by omega
      rcases casesM with hm|hm|hm
      · rcases rt with hr|hr <;> rw [hm,hr]
        · exact local_cap.1
        · exact extra_cap.1
      · rcases rt with hr|hr <;> rw [hm,hr]
        · exact local_cap.2.1
        · exact local_cap.2.2
      · have := rest hm
        have hr : (trace f s).length = 4 := by omega
        rw [hm,hr]
        exact extra_cap.2

theorem binom96_seven_colorable : ∃ c : Fin 9 → Fin 7, IsCStrongColoring binom96 4 c :=
  at_most_nineteen _ binom96_intersecting (by decide)

#print axioms set_family_iff
#print axioms palette_iff_image
#print axioms transversal_colorable
#print axioms small_edge
#print axioms binom96_intersecting
#print axioms binom_9_6_not_6_colorable
#print axioms binom96_seven_colorable
#print axioms split_residuals
#print axioms two_color_extension
#print axioms at_most_nineteen
#print axioms short_donor
#print axioms seven_transversal
#print axioms rank_at_most_eight
#print axioms short_subedges

end HypergraphColoring
