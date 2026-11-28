import HypergraphColoring.Core

namespace HypergraphColoring

private def prefixJ (T : List (Fin n)) (j : Nat) (e : List (Fin n)) :=
  (T.filter (· ∈ e)).take j

private def tailJ (T : List (Fin n)) (j : Nat) (e : List (Fin n)) :=
  e.filter (· ∉ prefixJ T j e)

private theorem cut_exists (T e : List (Fin n)) (j : Nat) (hj : j ≤ (trace T e).length) :
    ∃ k, (trace (T.take k) e).length = j := by
  induction T generalizing j with
  | nil => simp [trace] at hj; exact ⟨0, by simp [trace, hj]⟩
  | cons v T ih =>
    cases j with
    | zero => exact ⟨0, by simp [trace]⟩
    | succ j =>
      by_cases hv : v ∈ e
      · simp [trace, hv] at hj
        obtain ⟨k, hk⟩ := ih j hj
        exact ⟨k+1, by simpa [trace, hv] using hk⟩
      · simp [trace, hv] at hj
        obtain ⟨k,hk⟩ := ih (j+1) hj
        exact ⟨k+1, by simpa [trace, hv] using hk⟩

/-- Delete the first j transversal vertices of each edge, in the common order on T. -/
theorem ordered_transversal_bound (H : Hypergraph n) (h : IsTIntersecting H t)
    (T : List (Fin n)) (hT : T.Nodup)
    (hit : ∀ e, H.edge e → j ≤ (trace e T).length)
    (hj : 1 ≤ j) (hjt : j ≤ t) (U : Nat)
    (hU : ∀ K : Hypergraph n, IsTIntersecting K (t - j) →
      ∃ c : Fin n → Fin U, IsCStrongColoring K (t - j + 1) c) :
    ∃ c : Fin n → Fin (T.length + U), IsCStrongColoring H (t + 1) c := by
  classical
  have cuts (e) (he : H.edge e) : ∃ k, 0 < k ∧ (trace (T.take k) e).length = j := by
    obtain ⟨k,hk⟩ := cut_exists T e j (by
      apply Nat.le_trans (hit e he)
      apply List.Nodup.length_le_of_subset ((H.nodup he).filter _)
      intro x hx
      simpa [trace,and_comm] using hx)
    cases k with
    | zero => simp [trace] at hk; exact False.elim ((show j ≠ 0 from Nat.ne_of_gt hj) hk.symm)
    | succ k => exact ⟨k+1,Nat.zero_lt_succ _,hk⟩
  let k (e : List (Fin n)) := if he : H.edge e then (cuts e he).choose else 0
  let pre := prefixJ T j
  let tail := tailJ T j
  have cutLen (e) (he : H.edge e) : (trace (T.take (k e)) e).length = j := by
    simpa [k,he] using (cuts e he).choose_spec.2
  have atCut (e) (he : H.edge e) : pre e = trace (T.take (k e)) e := by
    have splitT : trace T e = trace (T.take (k e)) e ++ trace (T.drop (k e)) e := by
      simp [trace, ← List.filter_append]
    change (trace T e).take j = _
    rw [splitT,← cutLen e he,List.take_left]
  have plen (e) (he : H.edge e) : (pre e).length = j := by rw [atCut e he,cutLen e he]
  have pm {x e} (he : H.edge e) : x ∈ pre e ↔ x ∈ T.take (k e) ∧ x ∈ e := by simp [atCut e he,trace]
  have tm {x e} : x ∈ tail e ↔ x ∈ e ∧ x ∉ pre e := by simp [tail,tailJ,pre]
  let K := Hypergraph.ofFamily (fun s => ∃ e, H.edge e ∧ ∀ v, s v ↔ v ∈ tail e)
  have loss (e f) (he : H.edge e) (hf : H.edge f) (le : k e ≤ k f) :
      t ≤ j + (trace (tail e) (tail f)).length := by
    have inc : trace e f ⊆ pre f ++ trace (tail e) (tail f) := by
      intro v hv
      obtain ⟨ve,vf⟩ : v ∈ e ∧ v ∈ f := by simpa [trace] using hv
      by_cases vp : v ∈ pre f
      · simp [vp]
      have ne : v ∉ pre e := fun a => vp ((pm hf).mpr ⟨List.take_subset_take_left T le ((pm he).mp a).1,vf⟩)
      simp [trace,tm.mpr ⟨ve,ne⟩,tm.mpr ⟨vf,vp⟩]
    simpa [plen f hf] using Nat.le_trans (h e he f hf) (List.Nodup.length_le_of_subset ((H.nodup he).filter _) inc)
  have inter : IsTIntersecting K (t-j) := by
    rintro a ⟨da,e,he,ea⟩ b ⟨_,f,hf,fb⟩
    have forward (u v) (du : u.Nodup) (hu : ∀ x, x ∈ u ↔ x ∈ a)
        (hv : ∀ x, x ∈ v ↔ x ∈ b) : (trace u v).length ≤ (trace a b).length := by
      apply List.Nodup.length_le_of_subset (du.filter _)
      intro x hx
      simpa [trace,hu,hv] using hx
    rcases Nat.le_total (k e) (k f) with le|le
    · have := forward (tail e) (tail f) ((H.nodup he).filter _) (fun x => (ea x).symm) (fun x => (fb x).symm)
      have := loss e f he hf le
      omega
    · have inc : trace (tail f) (tail e) ⊆ trace a b := by
        intro x hx
        obtain ⟨xf,xe⟩ : x ∈ tail f ∧ x ∈ tail e := by simpa [trace] using hx
        exact List.mem_filter.mpr ⟨(ea x).mpr xe,by simpa using (fb x).mpr xf⟩
      have tmp : (trace (tail f) (tail e)).length ≤ (trace a b).length := List.Nodup.length_le_of_subset (((H.nodup hf).filter _).filter _) inc
      have := loss f e hf he le
      omega
  obtain ⟨c,hc⟩ := hU K inter
  let ink (v : Fin n) : Fin (T.length + U) :=
    if hv : v ∈ T then (⟨T.idxOf v,List.idxOf_lt_length_of_mem hv⟩ : Fin T.length).castAdd U
    else (c v).natAdd T.length
  let decode : Fin (T.length + U) → Fin U := Fin.addCases (fun i => c (T.get i)) id
  have recovers (v) : decode (ink v) = c v := by
    by_cases hv : v ∈ T
    · simp only [ink,dite_eq_left hv,decode,Fin.addCases_left,List.get_eq_getElem,List.getElem_idxOf]
    · simp [ink,hv,decode,Fin.addCases_right]
  have unique {v w} (hv : v ∈ T) (eq : ink v = ink w) : v = w := by
    by_cases hw : w ∈ T
    · have idx : T.idxOf v = T.idxOf w := by simpa [ink,hv,hw] using congrArg Fin.val eq
      have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
      have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hw)
      grind
    · have := congrArg Fin.val eq
      simp [ink,hv,hw] at this
      have := List.idxOf_lt_length_of_mem hv
      omega
  refine ⟨ink, ?_⟩
  intro e he p hp
  let used := (pre e).map ink
  have inside {v} (hv : v ∈ pre e) := List.take_subset (k e) T ((pm he).mp hv).1
  have nd : used.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (((hT.filter _).take) : (pre e).Nodup)
    intro v w hv _ ne eq
    exact ne (unique (inside hv) eq)
  have bound : used.length ≤ (p.filter (· ∈ used)).length := by
    apply nd.length_le_of_subset
    intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    simp [hi,hp (List.mem_map.mpr ⟨v,((pm he).mp hv).2,rfl⟩)]
  have edge : K.edge (tail e) := ⟨(H.nodup he).filter _,e,he,fun _ => Iff.rfl⟩
  have rest := hc (tail e) edge ((p.filter (· ∉ used)).map decode) (by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    have fresh : ink v ∉ used := by
      intro a
      obtain ⟨w,hw,eq⟩ := List.mem_map.mp a
      exact (tm.mp hv).2 (unique (inside hw) eq ▸ hw)
    exact List.mem_map.mpr ⟨ink v,by simp [fresh,hp (List.mem_map.mpr ⟨v,(tm.mp hv).1,rfl⟩)],recovers v⟩)
  have coverage : e ⊆ pre e ++ tail e := by
    intro v hv
    by_cases a : v ∈ pre e <;> simp [a,tm,hv]
  have size := (H.nodup he).length_le_of_subset coverage
  have parts := List.length_eq_countP_add_countP (fun i => decide (i ∈ used)) (l := p)
  simp [List.countP_eq_length_filter] at parts
  have eqpred : (fun i => !decide (i ∈ used)) = (fun i => decide (i ∉ used)) := by
    funext i; by_cases hi : i ∈ used <;> simp [hi]
  rw [eqpred] at parts
  rw [show used.length = j by simp [used,plen e he]] at bound
  simp [plen e he] at size
  simp only [List.length_map] at rest
  change j ≤ (p.filter (· ∈ used)).length at bound
  omega

private theorem subset_back {s e : List α} (nd : e.Nodup) (inc : e ⊆ s)
    (le : s.length ≤ e.length) : s ⊆ e := by
  intro x hx
  apply Classical.byContradiction
  intro miss
  have d : (x :: e).Nodup := List.nodup_cons.mpr ⟨miss,nd⟩
  have := d.length_le_of_subset (List.cons_subset.mpr ⟨hx,inc⟩)
  simp at this
  omega

private theorem least_cost {P : α → Prop} (cost : α → Nat) (a : α) (ha : P a) :
    ∃ b, P b ∧ ∀ c, P c → cost b ≤ cost c := by
  suffices ∀ m x, cost x = m → P x → ∃ b, P b ∧ ∀ c, P c → cost b ≤ cost c by
    exact this _ a rfl ha
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro x eq hx
    by_cases h : ∀ c, P c → cost x ≤ cost c
    · exact ⟨x,hx,h⟩
    · simp only [Classical.not_forall] at h
      obtain ⟨c,hc,lt⟩ := h
      exact ih (cost c) (by omega) c rfl hc

private theorem trace_mem {v : Fin n} {e s : List (Fin n)} :
    v ∈ trace e s ↔ v ∈ e ∧ v ∈ s := by simp [trace]

/-- A tight two-point trace can borrow an unused transversal color at one exterior vertex. -/
theorem two_cover_five_seven_colorable (H : Hypergraph n) (h : IsTIntersecting H 3)
    (T : List (Fin n)) (hT : T.Nodup) (len : T.length ≤ 5)
    (hit : ∀ e, H.edge e → 2 ≤ (trace e T).length) :
    ∃ c : Fin n → Fin 7, IsCStrongColoring H 4 c := by
  classical
  by_cases small : ∃ s, H.edge s ∧ s.length ≤ 6
  · obtain ⟨s,hs,ls⟩ := small
    exact small_edge H h s hs ls
  let R (e : List (Fin n)) := residual T e
  have rm {v e} : v ∈ R e ↔ v ∈ e ∧ v ∉ T := by simp [R,residual]
  let tight (e : List (Fin n)) := H.edge e ∧ (trace e T).length = 2
  by_cases existsT : ∃ e, tight e
  case neg =>
    apply transversal_colorable H T (Nat.le_trans len (by decide))
    intro e he
    have := hit e he
    have ne : (trace e T).length ≠ 2 := fun eq => existsT ⟨e,he,eq⟩
    omega
  obtain ⟨a,ha⟩ := existsT
  obtain ⟨A,hA,best⟩ := least_cost (P := tight) (fun e => (R e).length) a ha
  obtain ⟨ha,la⟩ := hA
  have cover (e) : e ⊆ trace e T ++ R e := by
    intro v hv
    by_cases ht : v ∈ T <;> simp [trace_mem,rm,hv,ht]
  have large (e) (he : H.edge e) : 7 ≤ e.length := by
    have : ¬ e.length ≤ 6 := fun l => small ⟨e,he,l⟩
    omega
  have ext (e) (he : H.edge e) : 7 ≤ (trace e T).length + (R e).length := by
    simpa using Nat.le_trans (large e he) ((H.nodup he).length_le_of_subset (cover e))
  obtain ⟨x,hx⟩ : ∃ x, x ∈ R A := List.length_pos_iff_exists_mem.mp (by have := ext A ha; omega)
  let ink (v : Fin n) : Fin 7 := if hv : v ∈ T then
      ⟨T.idxOf v,by have := List.idxOf_lt_length_of_mem hv; omega⟩ else 0
  have low {v} (hv : v ∈ T) : (ink v).val < 5 := by
    simp [ink,hv]
    exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hv) len
  have inj {v w} (hv : v ∈ T) (hw : w ∈ T) (eq : ink v = ink w) : v = w := by
    have idx : T.idxOf v = T.idxOf w := by simpa [ink,hv,hw] using congrArg Fin.val eq
    have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
    have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hw)
    grind
  let S := trace A T
  obtain ⟨b,hb,hbS⟩ : ∃ b : Fin 7, b.val < 5 ∧ b ∉ S.map ink := by
    apply Classical.byContradiction
    intro neg
    have no (i : Fin 7) (hi : i.val < 5) : i ∈ S.map ink := Classical.byContradiction (fun miss => neg ⟨i,hi,miss⟩)
    have sub : ([0,1,2,3,4] : List (Fin 7)) ⊆ S.map ink := by
      intro i hi; apply no i; simp at hi; rcases hi with h|h|h|h|h <;> subst i <;> decide
    have := List.Nodup.length_le_of_subset (by decide : ([0,1,2,3,4] : List (Fin 7)).Nodup) sub
    simp [S,la] at this
  let multi := ∃ B, tight B ∧ R B ⊆ R A ∧ R A ⊆ R B ∧ ¬ trace B T ⊆ S
  let c (v : Fin n) : Fin 7 := if v ∈ T then ink v else
    if v = x then (if multi then 6 else b) else if v ∈ R A then 5 else 6
  refine ⟨c,?_⟩
  intro e he p hp
  have palette {v} (hv : v ∈ e) : c v ∈ p := hp (List.mem_map.mpr ⟨v,hv,rfl⟩)
  let L := (trace e T).map ink
  have nd : L.Nodup := by
    apply List.pairwise_map.mpr
    have inOrder : (trace e T).Perm (trace T e) :=
      (List.perm_ext_iff_of_nodup ((H.nodup he).filter _) (hT.filter _)).mpr (fun v => by simp [and_comm])
    apply List.Pairwise.imp_of_mem _ (inOrder.nodup_iff.mpr (hT.filter _))
    intro v w hv hw ne eq
    exact ne (inj (trace_mem.mp hv).2 (trace_mem.mp hw).2 eq)
  have lsub : L ⊆ p := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    simpa [c,(trace_mem.mp hv).2] using palette (trace_mem.mp hv).1
  have high (i : Fin 7) (hi : 5 ≤ i.val) : i ∉ L := by
    intro hm
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    have := low (trace_mem.mp hv).2
    omega
  have no5 := high 5 (by decide)
  have no6 := high 6 (by decide)
  have base := nd.length_le_of_subset lsub
  have ll : L.length = (trace e T).length := List.length_map ink
  have lb := hit e he
  apply Classical.byContradiction
  intro bad
  have lp : p.length ≤ 3 := by omega
  have tr : (trace e T).length ≤ 3 := by omega
  have ndR : (R e).Nodup := (H.nodup he).filter _
  have other : ∃ y ∈ R e, y ≠ x := by
    apply Classical.byContradiction
    intro neg
    have inc : R e ⊆ [x] := by intro y hy; simp; grind
    have := ndR.length_le_of_subset inc
    have := ext e he
    simp at *
    omega
  obtain ⟨y,hy,yx⟩ := other
  have colors {v} (hv : v ∈ R e) (vx : v ≠ x) :
      (if v ∈ R A then (5 : Fin 7) else 6) ∈ p := by
    simpa [c,(rm.mp hv).2,vx] using palette (rm.mp hv).1
  have one : (5 : Fin 7) ∈ p ∨ (6 : Fin 7) ∈ p := by
    have := colors hy yx; split at this <;> grind
  have extra {i : Fin 7} (hi : i ∈ p) (miss : i ∉ L) : L.length+1 ≤ p.length :=
    (List.nodup_cons.mpr ⟨miss,nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hi,lsub⟩)
  have two {i k : Fin 7} (hi : i ∈ p) (hk : k ∈ p) (mi : i ∉ L) (mk : k ∉ L) (ne : i ≠ k) : False := by
    have d : (i::k::L).Nodup := by simp [mi,mk,ne,nd]
    have := d.length_le_of_subset (List.cons_subset.mpr ⟨hi,List.cons_subset.mpr ⟨hk,lsub⟩⟩)
    simp at this; omega
  have te : tight e := ⟨he, by rcases one with hi|hi <;> first | have := extra hi no5; omega | have := extra hi no6; omega⟩
  have common {B} (hB : tight B) (inc : R B ⊆ R A)
      (onlyX : ∀ v ∈ R e, v ∈ R A → v = x) : trace e T ⊆ trace B T := by
    have sub : trace e B ⊆ x :: trace e T := by
      intro v hv
      obtain ⟨ve,vB⟩ := trace_mem.mp hv
      by_cases vt : v ∈ T
      · exact List.mem_cons_of_mem _ (trace_mem.mpr ⟨ve,vt⟩)
      · simp [onlyX v (rm.mpr ⟨ve,vt⟩) (inc (rm.mpr ⟨vB,vt⟩))]
    have rev := subset_back ((H.nodup he).filter _) sub (by
      change (trace e T).length + 1 ≤ (trace e B).length; rw [te.2]; exact h e he B hB.1)
    intro v hv
    exact trace_mem.mpr ⟨(trace_mem.mp (rev (List.mem_cons_of_mem _ hv))).2,(trace_mem.mp hv).2⟩
  by_cases red : (5 : Fin 7) ∈ p
  · have blue : (6 : Fin 7) ∉ p := fun blue => two red blue no5 no6 (by decide)
    have inc : R e ⊆ R A := by
      intro v hv; by_cases eq : v = x
      · exact eq ▸ hx
      · apply Classical.byContradiction
        intro miss
        exact blue (by simpa [miss] using colors hv eq)
    have rev := subset_back ndR inc (best e te)
    have xc := palette (rm.mp (rev hx)).1
    by_cases m : multi
    · exact blue (by simpa [c,(rm.mp hx).2,m] using xc)
    · have ss : trace e T ⊆ S := Classical.byContradiction (fun neg => m ⟨e,te,inc,rev,neg⟩)
      have mb : b ∉ L := fun hm => hbS (List.map_subset ink ss hm)
      exact two red (by simpa [c,(rm.mp hx).2,m] using xc : b ∈ p) no5 mb (by intro eq; subst b; contradiction)
  · have onlyX : ∀ v ∈ R e, v ∈ R A → v = x := by
      intro v hv ha
      apply Classical.byContradiction
      intro ne
      exact red (by simpa [ha] using colors hv ne)
    have ss := common (B := A) ⟨ha,la⟩ (List.Subset.refl _) onlyX
    have m : ¬multi := by
      rintro ⟨B,hB,inc,_,ne⟩
      have back := subset_back ((H.nodup he).filter _) (common hB inc onlyX) (by rw [hB.2]; exact lb)
      exact ne (List.Subset.trans back ss)
    have xe : x ∈ e := by
      apply Classical.byContradiction
      intro neg
      have sub : trace e A ⊆ trace e T := by
        intro v hv
        obtain ⟨ve,va⟩ := trace_mem.mp hv
        by_cases vt : v ∈ T
        · exact trace_mem.mpr ⟨ve,vt⟩
        · exact False.elim (neg (onlyX v (rm.mpr ⟨ve,vt⟩) (rm.mpr ⟨va,vt⟩) ▸ ve))
      have sz : (trace e A).length ≤ (trace e T).length := List.Nodup.length_le_of_subset ((H.nodup he).filter _) sub
      rw [te.2] at sz
      have := h e he A ha
      omega
    have bp : b ∈ p := by simpa [c,(rm.mp hx).2,m] using palette xe
    exact two bp (one.resolve_left red) (fun hm => hbS (List.map_subset ink ss hm)) no6
      (by intro eq; subst b; contradiction)

private theorem trace_extension (H : Hypergraph n) (h : IsTIntersecting H r)
    (S : List (Fin n)) (hs : H.edge S) (minimal : ∀ e, H.edge e → e ⊆ S → S ⊆ e)
    (triple : ∀ e, H.edge e → ∀ f, H.edge f → d ≤ (trace (trace e f) S).length)
    (hk : r < k) (color : ∀ K : Hypergraph n, IsTIntersecting K d →
      ∃ c : Fin n → Fin k, IsCStrongColoring K r c) :
    ∃ c : Fin n → Fin (k+1), IsCStrongColoring H (r+1) c := by
  classical
  by_cases small : S.length ≤ k
  · exact transversal_colorable H S small (fun e he => h e he S hs)
  let K := Hypergraph.ofFamily (fun s => ∃ e, H.edge e ∧ ∀ x, s x ↔ x ∈ trace e S)
  have inter : IsTIntersecting K d := by
    rintro a ⟨_,e,he,ha⟩ b ⟨_,f,hf,hb⟩
    apply Nat.le_trans (triple e he f hf)
    apply List.Nodup.length_le_of_subset (((H.nodup he).filter _).filter _)
    intro v hv
    obtain ⟨⟨ve,vf⟩,vs⟩ := (and_congr_left (fun _ => trace_mem)).mp (trace_mem.mp hv)
    exact trace_mem.mpr ⟨(ha v).mpr (trace_mem.mpr ⟨ve,vs⟩),(hb v).mpr (trace_mem.mpr ⟨vf,vs⟩)⟩
  have ke (e) (he : H.edge e) : K.edge (trace e S) :=
    ⟨(H.nodup he).filter _,e,he,fun _ => Iff.rfl⟩
  obtain ⟨c,hc⟩ := color K inter
  let img := (List.finRange k).filter (· ∈ S.map c)
  have im (i : Fin k) : i ∈ img ↔ i ∈ S.map c := by simp [img]
  have nd : img.Nodup := (List.nodup_finRange k).filter _
  have card : r ≤ img.length := by
    have eqn : trace S S = S := List.filter_eq_self.mpr (by simp)
    have good := hc _ (ke S hs)
    rw [eqn] at good
    have := good img (fun i hi => (im i).mpr hi)
    omega
  have refined : ∃ g : Fin n → Fin k,
      (∀ e, H.edge e → ∀ p, (trace e S).map g ⊆ p → r ≤ p.length) ∧
      (∀ p, S.map g ⊆ p → r+1 ≤ p.length) := by
    have old (e) (he : H.edge e) (p) (cover : (trace e S).map c ⊆ p) : r ≤ p.length := by
      have := hc _ (ke e he) p cover
      have := h e he S hs
      omega
    by_cases large : r+1 ≤ img.length
    · exact ⟨c,old,fun _ cov => Nat.le_trans large (nd.length_le_of_subset (fun i hi => cov ((im i).mp hi)))⟩
    obtain ⟨b,hb⟩ : ∃ b : Fin k, b ∉ img := by
      apply Classical.byContradiction; intro no
      have sub : List.finRange k ⊆ img := by intro i _; exact Classical.byContradiction (fun hi => no ⟨i,hi⟩)
      have := (List.nodup_finRange k).length_le_of_subset sub
      simp at this; omega
    obtain ⟨x,hx,y,hy,ne,same⟩ : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ c x = c y := by
      apply Classical.byContradiction; intro no
      have distinct : (S.map c).Nodup := by
        apply List.pairwise_map.mpr
        apply List.Pairwise.imp_of_mem _ (H.nodup hs)
        intro a b ha hb ne eq
        exact no ⟨a,ha,b,hb,ne,eq⟩
      have := distinct.length_le_of_subset (l₂ := List.finRange k) (fun _ _ => List.mem_finRange _)
      simp at this; omega
    let g v := if v = x then b else c v
    have unused {v} (hv : v ∈ S) : c v ≠ b := fun eq => hb ((im b).mpr (List.mem_map.mpr ⟨v,hv,eq⟩))
    refine ⟨g,?_,?_⟩
    · intro e he p cov
      let dec i := if i = b then c x else i
      have sub : (trace e S).map c ⊆ p.map dec := by
        intro i hi
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
        refine List.mem_map.mpr ⟨g v,cov (List.mem_map.mpr ⟨v,hv,rfl⟩),?_⟩
        by_cases eq : v = x <;> simp [g,dec,eq,unused (trace_mem.mp hv).2]
      simpa using old e he _ sub
    · intro p cov
      have inc : b :: img ⊆ p := by
        apply List.cons_subset.mpr
        refine ⟨cov (List.mem_map.mpr ⟨x,hx,by simp [g]⟩),?_⟩
        intro i hi
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((im i).mp hi)
        by_cases eq : v = x
        · subst v; exact cov (List.mem_map.mpr ⟨y,hy,by simp [g,Ne.symm ne,same]⟩)
        · exact cov (List.mem_map.mpr ⟨v,hv,by simp [g,eq]⟩)
      have := (List.nodup_cons.mpr ⟨hb,nd⟩).length_le_of_subset inc
      simp at this; omega
  obtain ⟨g,good,full⟩ := refined
  let ink v : Fin (k+1) := if v ∈ S then (g v).castSucc else Fin.last k
  refine ⟨ink,?_⟩
  intro e he p cov
  let q := p.filterMap (fun i => if lt : i.val < k then some (⟨i.val,lt⟩ : Fin k) else none)
  have inc {v} (ve : v ∈ e) (vs : v ∈ S) : g v ∈ q := by
    apply List.mem_filterMap.mpr
    exact ⟨ink v,cov (List.mem_map.mpr ⟨v,ve,rfl⟩),by simp [ink,vs]⟩
  by_cases sub : e ⊆ S
  · have enough := full q (by
      intro i hi; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
      exact inc (minimal e he sub hv) hv)
    have bound : q.length ≤ p.length := List.length_filterMap_le ..
    omega
  · have enough := good e he q (by
      intro i hi; obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
      exact inc (trace_mem.mp hv).1 (trace_mem.mp hv).2)
    obtain ⟨v,ve,vs⟩ : ∃ v ∈ e, v ∉ S := Classical.byContradiction (fun no => sub (by
      intro w hw; exact Classical.byContradiction (fun miss => no ⟨w,hw,miss⟩)))
    have last : Fin.last k ∈ p := by simpa [ink,vs] using cov (List.mem_map.mpr ⟨v,ve,rfl⟩)
    have strict : q.length < p.length := by
      have eqn : q.length = (p.filter fun i => i.val < k).length := by
        dsimp [q]
        generalize p = l
        induction l with
        | nil => rfl
        | cons i p ih => by_cases lt : i.val < k <;> simp [lt,ih]
      rw [eqn]
      exact List.length_filter_lt_length_iff_exists.mpr ⟨Fin.last k,last,by simp⟩
    omega

/- In a triple with empty intersection, regions 0,1 miss anchor 0,
2,3 miss anchor 1, and 4,5 miss anchor 2. Even regions contain one
distinguished point. Regions 6,7,8 are private to anchors 0,1,2. -/
private def inAnchor (r : Fin 9) (k : Fin 3) : Bool :=
  if r.val < 6 then decide (r.val / 2 ≠ k.val) else decide (r.val = k.val+6)

private def live (m : Fin 8) (r : Fin 9) : Bool := r.val < 6 || m.val.testBit (r.val-6)

private def middle (m : Fin 8) : Nat :=
  if m.val.testBit 0 == m.val.testBit 2 then 1
  else if m.val.testBit 1 == m.val.testBit 2 then 0 else 2

private def insColor (m : Fin 8) (r : Fin 9) : Fin 5 :=
  let b := middle m
  let a := (b+2)%3
  let z := (b+1)%3
  if r.val ≥ 6 then (if r.val-6 = a then 0 else if r.val-6 = b then 1 else 2)
  else if r.val/2 = a then 4
  else if r.val/2 = b then (if r.val%2 = 0 then 0 else 2)
  else if r.val/2 = z then (if r.val%2 = 0 then 1 else 3) else 0

private def candidate (m : Fin 8) (i j : Fin 5) (r : Fin 9) : Bool :=
  live m r && (insColor m r == i || insColor m r == j)

private def outer1 (m : Fin 8) : Fin 5 := if m.val ∈ [3,5,6] then 1 else 0
private def outer2 (m : Fin 8) : Fin 5 := if m.val = 7 then 1 else outer1 m

private def occupiedPrivate (m : Fin 8) := ((List.finRange 3).filter fun k => m.val.testBit k.val).length

set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 4000000 in
private theorem cg_cases : ∀ (m : Fin 8) (i j : Fin 5),
    let pool := candidate m i j
    -- A two-color edge meets some anchor in at most one distinguished vertex.
    (∃ k : Fin 3, ∃ s : Fin 3, ∀ r, pool r → inAnchor r k → r.val = 2*s.val) ∨
    (( -- Every edge confined to the union contradicts one extremal condition.
      (∃ k : Fin 3, (∀ r, pool r → inAnchor r k) ∧ ∃ r, live m r ∧ inAnchor r k ∧ !pool r) ∨
      (∃ k : Fin 3, (∀ r, pool r → ∃ l : Fin 3, l ≠ k ∧ !(inAnchor r l)) ∧
       ((∃ r, live m r ∧ !pool r ∧ ∀ l, l ≠ k → !(inAnchor r l)) ∨
        (occupiedPrivate m < 2 ∧ ∀ l : Fin 3, l ≠ k →
          ∃ r, live m r ∧ !pool r ∧ inAnchor r l ∧
            ∀ u : Fin 3, u ≠ k → u ≠ l → !(inAnchor r u))))) ∧
      ((outer1 m ∈ [i,j] → m.val = 7 ∧ ∀ r, pool r → insColor m r ∈ [0,4]) ∧
       (outer2 m ∈ [i,j] → m.val = 7 ∧ ∀ r, pool r → insColor m r ∈ [1,2]))) := by
  dsimp only
  decide +kernel

private def bits (a b c : Bool) : Fin 8 :=
  if a then (if b then (if c then 7 else 3) else (if c then 5 else 1))
  else (if b then (if c then 6 else 2) else (if c then 4 else 0))

private def tripleBits (p : Fin 3 → Bool) := bits (p 0) (p 1) (p 2)

private theorem bit_spec (p : Fin 3 → Bool) (i : Fin 3) :
    (tripleBits p).val.testBit i.val = p i := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl|rfl|rfl <;>
    cases a : p 0 <;> cases b : p 1 <;> cases c : p 2 <;> simp [tripleBits,a,b,c,bits] <;> decide

private def miss (s : Fin 8) : Fin 3 := if s = 6 then 0 else if s = 5 then 1 else 2
private def region (s : Fin 8) (special : Bool) : Fin 9 :=
  if s = 1 then 6 else if s = 2 then 7 else if s = 4 then 8
  else if s = 6 then (if special then 0 else 1)
  else if s = 5 then (if special then 2 else 3)
  else if special then 4 else 5

private theorem regions : ∀ (s : Fin 8) (u : Bool), s ≠ 0 → s ≠ 7 →
    (∀ k, inAnchor (region s u) k = s.val.testBit k.val) ∧
    (∀ j : Fin 3, (region s u).val = 2*j.val → u ∧ miss s = j) := by decide +kernel

private def doubleMask (k : Fin 3) : Fin 8 := if k = 0 then 6 else if k = 1 then 5 else 3
private def singleMask (k : Fin 3) : Fin 8 := if k = 0 then 1 else if k = 1 then 2 else 4

private theorem mask_chars : (∀ (k : Fin 3) (s : Fin 8),
    ((∀ j : Fin 3, s.val.testBit j.val = decide (j ≠ k)) ↔ s = doubleMask k) ∧
    ((∀ j : Fin 3, s.val.testBit j.val = decide (j = k)) ↔ s = singleMask k)) ∧
    (∀ (s : Fin 8), (s = 0 ↔ ∀ j : Fin 3, !(s.val.testBit j.val)) ∧
      (s = 7 ↔ ∀ j : Fin 3, s.val.testBit j.val)) := by decide +kernel

private abbrev Anchors n := Fin 3 → List (Fin n)
private def signature (A : Anchors n) (v : Fin n) := tripleBits (fun i => decide (v ∈ A i))
private def privMask (A : Anchors n) : Fin 8 := tripleBits (fun i =>
    (List.finRange n).any (fun v => signature A v == singleMask i))
private def unionList (A : Anchors n) := (List.finRange n).filter (fun v => signature A v != 0)
private def score (A : Anchors n) := 4*(unionList A).length + (3-occupiedPrivate (privMask A))
private def emptyMeet (A : Anchors n) := ∀ v, signature A v ≠ 7

private theorem sig_bit (A : Anchors n) (v : Fin n) (k : Fin 3) :
    (signature A v).val.testBit k.val = decide (v ∈ A k) := bit_spec _ _
private theorem mem_union {A : Anchors n} {v} : v ∈ unionList A ↔ ∃ k, v ∈ A k := by
  simp [unionList,mask_chars.2 _ |>.1,sig_bit]

private theorem priv_bit (A : Anchors n) (k : Fin 3) :
    (privMask A).val.testBit k.val = true ↔ ∃ v, signature A v = singleMask k := by
  rw [privMask,bit_spec]
  simp

private theorem priv_iff (A : Anchors n) (v : Fin n) (k : Fin 3) :
    signature A v = singleMask k ↔ ∀ i, (v ∈ A i ↔ i = k) := by
  rw [← (mask_chars.1 k _).2]
  simp [sig_bit]

private theorem region_system (A : Anchors n) (empty : emptyMeet A)
    (inter : ∀ k l, 2 ≤ (trace (A k) (A l)).length)
    (nd : ∀ k, (A k).Nodup) :
    ∃ z : Fin n → Fin 9, ∃ point : Fin 3 → Fin n,
      (∀ v ∈ unionList A, ∀ k, inAnchor (z v) k = decide (v ∈ A k)) ∧
      (∀ v ∈ unionList A, live (privMask A) (z v)) ∧
      (∀ r, live (privMask A) r → ∃ v ∈ unionList A, z v = r) ∧
      (∀ v ∈ unionList A, ∀ k : Fin 3, (z v).val = 2*k.val → v = point k) := by
  have doubles (k : Fin 3) : ∃ x y, x ≠ y ∧ signature A x = doubleMask k ∧ signature A y = doubleMask k := by
    let a := k+1
    let b := k+2
    have ids : ∀ i : Fin 3, i = k ∨ i = a ∨ i = b := by
      revert k; decide +kernel
    have distinct : k ≠ a ∧ k ≠ b := by revert k; decide +kernel
    have dm {v} (hv : v ∈ trace (A a) (A b)) : signature A v = doubleMask k := by
      obtain ⟨va,vb⟩ := trace_mem.mp hv
      have vk : v ∉ A k := by
        intro hit
        apply empty v
        apply (mask_chars.2 _).2.mpr
        intro i; rcases ids i with rfl|rfl|rfl <;> simp only [sig_bit,decide_eq_true_eq] <;> assumption
      apply (mask_chars.1 k _).1.mp
      intro i
      rcases ids i with eq|eq|eq <;> subst i <;> simp [sig_bit,va,vb,vk,Ne.symm distinct.1,Ne.symm distinct.2]
    have sz := inter a b
    have d : (trace (A a) (A b)).Nodup := (nd a).filter _
    generalize eq : trace (A a) (A b) = l at sz d
    cases l with
    | nil => simp at sz
    | cons x xs => cases xs with
      | nil => simp at sz
      | cons y ys =>
        exact ⟨x,y,by have := (List.nodup_cons.mp d).1; grind,
          dm (by simp [eq]),dm (by simp [eq])⟩
  let point k := (doubles k).choose
  let other k := (doubles k).choose_spec.choose
  have ds k : point k ≠ other k ∧ signature A (point k) = doubleMask k ∧
      signature A (other k) = doubleMask k := (doubles k).choose_spec.choose_spec
  let z v := region (signature A v) (decide (v = point (miss (signature A v))))
  have nz {v} (hv : v ∈ unionList A) : signature A v ≠ 0 := by simpa [unionList] using hv
  have ps : ∀ (s : Fin 8) (u : Bool) (m : Fin 8), s ≠ 0 → s ≠ 7 →
      (∀ k, s = singleMask k → m.val.testBit k.val) → live m (region s u) := by decide +kernel
  have existsR : ∀ (m : Fin 8) (r : Fin 9), live m r →
      (∃ k : Fin 3, m.val.testBit k.val ∧ ∀ u, region (singleMask k) u = r) ∨
      (∃ k : Fin 3, ∃ u : Bool, region (doubleMask k) u = r) := by decide +kernel
  have dd : ∀ k, miss (doubleMask k) = k := by decide +kernel
  have nn : (∀ k, doubleMask k ≠ 0) ∧ (∀ k, singleMask k ≠ 0) := by decide +kernel
  refine ⟨z,point,fun v hv k => ((regions _ _ (nz hv) (empty v)).1 k).trans (sig_bit A v k),
    fun v hv => ps _ _ _ (nz hv) (empty v) (fun k eq => (priv_bit A k).mpr ⟨v,eq⟩),?_,?_⟩
  · intro r hr
    rcases existsR _ r hr with ⟨k,bit,allU⟩|⟨k,u,eq⟩
    · obtain ⟨v,hv⟩ := (priv_bit A k).mp bit
      exact ⟨v,by simp [unionList,hv,nn.2 k],by simp [z,hv,allU]⟩
    · cases u with
      | true => exact ⟨point k,by simp [unionList,(ds k).2.1,nn.1 k],by simp [z,(ds k).2.1,dd,eq]⟩
      | false => exact ⟨other k,by simp [unionList,(ds k).2.2,nn.1 k],by simp [z,(ds k).2.2,dd,Ne.symm (ds k).1,eq]⟩
  · intro v hv k hk
    obtain ⟨u,eq⟩ := (regions _ _ (nz hv) (empty v)).2 k hk
    simpa [eq] using u

/-- Try the second exterior color at each new vertex. Keep the first color
exactly when the trial would complete a forbidden monochromatic residual. -/
private theorem sequential_exterior (order : List (Fin n)) {L R : List (Fin n) → Prop}
    (covers : ∀ e, L e → e ⊆ order) (leftNonempty : ∀ e, L e → e ≠ [])
    (rightNonempty : ∀ e, R e → e ≠ []) (cross : ∀ e, L e → ∀ f, R f → 2 ≤ (trace e f).length)
    (nd : ∀ e, L e → e.Nodup) :
    ∃ red : Fin n → Prop, (∀ e, L e → ∃ v ∈ e, ¬red v) ∧ (∀ f, R f → ∃ v ∈ f, red v) := by
  classical
  have extend (xs : List (Fin n)) : ∃ blue : List (Fin n),
      (∀ f, R f → ¬f ⊆ blue) ∧
      ∀ v ∈ xs, v ∉ blue → ∃ f, R f ∧ f ⊆ v::blue := by
    induction xs with
    | nil =>
      refine ⟨[],?_,by simp⟩
      intro f hf sub
      exact rightNonempty f hf (by simpa using sub)
    | cons v xs ih =>
      obtain ⟨blue,safe,witness⟩ := ih
      by_cases blocks : ∃ f, R f ∧ f ⊆ v::blue
      · refine ⟨blue,safe,?_⟩
        intro w hw miss
        rcases List.mem_cons.mp hw with rfl|old
        · exact blocks
        · exact witness w old miss
      · refine ⟨v::blue,fun f hf sub => blocks ⟨f,hf,sub⟩,?_⟩
        intro w hw miss
        obtain ⟨ne,oldMiss⟩ : w ≠ v ∧ w ∉ blue := by simpa using miss
        obtain ⟨f,hf,sub⟩ := witness w ((List.mem_cons.mp hw).resolve_left ne) oldMiss
        exact ⟨f,hf,fun u hu => by have := List.mem_cons.mp (sub hu); simp; grind⟩
  obtain ⟨blue,safe,witness⟩ := extend order
  refine ⟨(· ∉ blue),?_,?_⟩
  · intro e he
    apply Classical.byContradiction; intro neg
    have miss {v} (ve : v ∈ e) : v ∉ blue := fun vb => neg ⟨v,ve,by simpa using vb⟩
    obtain ⟨v,ve⟩ := List.exists_mem_of_ne_nil e (leftNonempty e he)
    obtain ⟨f,hf,sub⟩ := witness v (covers e he ve) (miss ve)
    have inc : trace e f ⊆ [v] := by
      intro w hw
      obtain ⟨we,wf⟩ := trace_mem.mp hw
      exact List.mem_singleton.mpr ((List.mem_cons.mp (sub wf)).resolve_right (miss we))
    have bound : (trace e f).length ≤ 1 := List.Nodup.length_le_of_subset ((nd e he).filter _) inc
    have := cross e he f hf
    omega
  · intro f hf
    apply Classical.byContradiction; intro neg
    exact safe f hf (fun v hv => Classical.byContradiction (fun miss => neg ⟨v,hv,miss⟩))

private theorem empty_triple_color (H : Hypergraph n) (h : IsTIntersecting H 2)
    (anti : ∀ e, H.edge e → ∀ f, H.edge f → e ⊆ f → f ⊆ e)
    (initial : Anchors n) (edges : ∀ k, H.edge (initial k)) (empty : emptyMeet initial) :
    ∃ c : Fin n → Fin 5, IsCStrongColoring H 3 c := by
  classical
  let valid (A : Anchors n) := (∀ k, H.edge (A k)) ∧ emptyMeet A
  obtain ⟨A,⟨edge,em⟩,best⟩ := least_cost (P := valid) score initial ⟨edges,empty⟩
  let U := unionList A
  let m := privMask A
  obtain ⟨z,point,zone,liveZ,rep,single⟩ := region_system A em (fun k l => h _ (edge k) _ (edge l))
    (fun k => H.nodup (edge k))
  have zi {v} (hu : v ∈ U) {k} : inAnchor (z v) k ↔ v ∈ A k := by simp [zone v hu k]
  let fits (e : List (Fin n)) (i j : Fin 5) := ∀ v ∈ e, v ∈ U → insColor m (z v) ∈ [i,j]
  have classify (e) (he : H.edge e) (i j) (fit : fits e i j) :
      (¬e ⊆ U) ∧ (outer1 m ∈ [i,j] → ∀ v ∈ e, v ∈ U → insColor m (z v) ∈ [0,4]) ∧
                  (outer2 m ∈ [i,j] → ∀ v ∈ e, v ∈ U → insColor m (z v) ∈ [1,2]) := by
    let pool := candidate m i j
    have inside {v} (ve : v ∈ e) (vu : v ∈ U) : pool (z v) := by
      have := fit v ve vu
      simpa [pool,candidate,liveZ v vu,m] using this
    rcases cg_cases m i j with thin|⟨elimCase,ext⟩
    · obtain ⟨k,s,only⟩ := thin
      have inc : trace e (A k) ⊆ [point s] := by
        intro v hv
        obtain ⟨ve,vk⟩ := trace_mem.mp hv
        have vu := mem_union.mpr ⟨k,vk⟩
        exact List.mem_singleton.mpr (single _ vu _ (only _ (inside ve vu) ((zi vu).mpr vk)))
      have bound : (trace e (A k)).length ≤ 1 := List.Nodup.length_le_of_subset ((H.nodup he).filter _) inc
      have := h e he _ (edge k)
      omega
    refine ⟨?_,fun o v ve vu => (ext.1 o).2 _ (inside ve vu),fun o v ve vu => (ext.2 o).2 _ (inside ve vu)⟩
    intro confined
    rcases elimCase with ⟨k,sub,r,hr,rk,rn⟩|⟨k,noMeet,replacement⟩
    · have inc : e ⊆ A k := fun v ve => (zi (confined ve)).mp (sub _ (inside ve (confined ve)))
      obtain ⟨v,vu,eq⟩ := rep r hr
      subst r
      have ve := anti e he _ (edge k) inc ((zi vu).mp rk)
      simp [show candidate m i j (z v) = true from inside ve vu] at rn
    let B (i : Fin 3) := if i = k then e else A i
    have vb : valid B := by
      constructor
      · intro i; by_cases eq : i = k <;> simp [B,eq,he,edge]
      · intro v bad
        have allB (i) : v ∈ B i := of_decide_eq_true ((sig_bit B v i).symm.trans ((mask_chars.2 _).2.mp bad i))
        have ve : v ∈ e := by simpa [B] using allB k
        have vu := confined ve
        obtain ⟨l,lk,absent⟩ := noMeet _ (inside ve vu)
        have vl : v ∈ A l := by simpa [B,lk] using allB l
        simp [(zi vu).mpr vl] at absent
    have subU : unionList B ⊆ U := by
      intro v hv; obtain ⟨i,vi⟩ := mem_union.mp hv
      by_cases eq : i = k
      · exact confined (by simpa [B,eq] using vi)
      · exact mem_union.mpr ⟨i,by simpa [B,eq] using vi⟩
    have du : (unionList B).Nodup := (List.nodup_finRange n).filter _
    have leU := du.length_le_of_subset subU
    have bound := best B vb
    change 4*U.length + (3-occupiedPrivate m) ≤ 4*(unionList B).length + (3-occupiedPrivate (privMask B)) at bound
    rcases replacement with ⟨r,hr,rn,absent⟩|⟨few,extra⟩
    · obtain ⟨v,vu,eq⟩ := rep r hr
      subst r
      have rev := subset_back du subU (by omega)
      obtain ⟨l,vl⟩ := mem_union.mp (rev vu)
      by_cases lk : l = k
      · have ve : v ∈ e := by simpa [B,lk] using vl
        simp [show candidate m i j (z v) = true from inside ve vu] at rn
      · have va : v ∈ A l := by simpa [B,lk] using vl
        have := absent l lk
        simp [(zi vu).mpr va] at this
    · have extraBit (l) (lk : l ≠ k) : (privMask B).val.testBit l.val := by
        obtain ⟨r,hr,rn,rl,others⟩ := extra l lk
        obtain ⟨v,vu,eq⟩ := rep r hr
        subst r
        apply (priv_bit B l).mpr
        refine ⟨v,(priv_iff B v l).mpr ?_⟩
        intro u
        by_cases uk : u = k
        · have ve : v ∉ e := by intro ve; simp [show candidate m i j (z v) = true from inside ve vu] at rn
          simp [B,uk,ve,Ne.symm lk]
        by_cases ul : u = l
        · simp [B,ul,lk,(zi vu).mp rl]
        · have miss : v ∉ A u := by
            intro hit
            have := others u uk ul
            simp [(zi vu).mpr hit] at this
          simp [B,uk,ul,miss]
      have enough : ∀ (p : Fin 8) (k : Fin 3), (∀ l : Fin 3, l ≠ k → p.val.testBit l.val) →
          2 ≤ occupiedPrivate p := by decide +kernel
      have := enough _ k extraBit
      omega
  let R := residual U
  let clan (o : Fin 5) (r : List (Fin n)) := ∃ e, H.edge e ∧ R e = r ∧
    ∃ i j, fits e i j ∧ o ∈ [i,j]
  have nonempty (o r) (hr : clan o r) : r ≠ [] := by
    obtain ⟨e,he,rfl,i,j,fit,_⟩ := hr
    intro nil
    apply (classify e he i j fit).1
    intro v ve
    apply Classical.byContradiction; intro vu
    have mem : v ∈ R e := by simp [R,residual,ve,vu]
    simp [nil] at mem
  obtain ⟨red,left,right⟩ := sequential_exterior (residual U (List.finRange n)) (L := clan (outer1 m)) (R := clan (outer2 m)) (by
    rintro _ ⟨e,_,rfl,_⟩ v hv
    have vu : v ∉ U := of_decide_eq_true (List.mem_filter.mp hv).2
    simp [residual,vu]) (nonempty (outer1 m)) (nonempty (outer2 m)) (by
    rintro _ ⟨e,he,rfl,i,j,fe,oe⟩ _ ⟨f,hf,rfl,k,l,ff,of'⟩
    apply Nat.le_trans (h e he f hf)
    apply List.Nodup.length_le_of_subset ((H.nodup he).filter _)
    intro v hv
    obtain ⟨ve,vf⟩ := trace_mem.mp hv
    have vu : v ∉ U := by
      intro vu
      have a := (classify e he i j fe).2.1 oe v ve vu
      have b := (classify f hf k l ff).2.2 of' v vf vu
      simp at a b; grind
    simp [R,residual,trace_mem,ve,vf,vu]) (by
    rintro _ ⟨e,he,rfl,_⟩; exact (H.nodup he).filter _)
  let c v := if v ∈ U then insColor m (z v) else if red v then outer1 m else outer2 m
  refine ⟨c,?_⟩
  intro e he p cov
  apply Classical.byContradiction; intro bad
  have lp : p.length ≤ 2 := by omega
  obtain ⟨i,j,sub⟩ : ∃ i j : Fin 5, p ⊆ [i,j] := by
    cases p with
    | nil => exact ⟨0,0,by simp⟩
    | cons i p => cases p with
      | nil => exact ⟨i,i,by simp⟩
      | cons j p => have eq : p = [] := by simpa using lp
                    subst p; exact ⟨i,j,List.Subset.refl _⟩
  have palette {v} (ve : v ∈ e) := sub (cov (List.mem_map.mpr ⟨v,ve,rfl⟩))
  have fit : fits e i j := fun v ve vu => by simpa [c,vu] using palette ve
  have outer {v} (hv : v ∈ R e) : (if red v then outer1 m else outer2 m) ∈ [i,j] := by
    obtain ⟨ve,vu⟩ : v ∈ e ∧ v ∉ U := by simpa [R,residual] using hv
    simpa [c,vu] using palette ve
  by_cases o : outer1 m ∈ [i,j]
  · obtain ⟨v,hv,neg⟩ := left _ ⟨e,he,rfl,i,j,fit,o⟩
    have oo : outer2 m ∈ [i,j] := by simpa [neg] using outer hv
    -- Only the disjoint pairs {0,4} and {1,2} can require exterior colors.
    have ae := (classify e he i j fit).2
    have hh := h e he (A 0) (edge 0)
    obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (trace e (A 0)).length by omega)
    obtain ⟨we,wa⟩ := trace_mem.mp hw
    have wu := mem_union.mpr ⟨0,wa⟩
    have f1 := ae.1 o w we wu
    have f2 := ae.2 oo w we wu
    simp at f1 f2; grind
  · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil (R e) (by
      intro nil
      apply (classify e he i j fit).1
      intro w we
      apply Classical.byContradiction; intro wu
      have mem : w ∈ R e := by simp [R,residual,we,wu]
      simp [nil] at mem)
    have oo : outer2 m ∈ [i,j] := by have := outer hv; split at this <;> grind
    obtain ⟨w,hw,pos⟩ := right _ ⟨e,he,rfl,i,j,fit,oo⟩
    exact o (by simpa [pos] using outer hw)

private theorem enlarge {H : Hypergraph n} (le : k ≤ l) (pos : 0 < k)
    (good : ∃ c : Fin n → Fin k, IsCStrongColoring H r c) :
    ∃ c : Fin n → Fin l, IsCStrongColoring H r c := by
  obtain ⟨c,hc⟩ := good
  let back (i : Fin l) : Fin k := if lt : i.val < k then ⟨i.val,lt⟩ else ⟨0,pos⟩
  refine ⟨fun v => (c v).castLE le,?_⟩
  intro e he p cov
  have bound := hc e he (p.map back) (by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    exact List.mem_map.mpr ⟨_,cov (List.mem_map.mpr ⟨v,hv,rfl⟩),by simp [back]⟩)
  simpa using bound

/-- Colucci and Gyárfás, Theorem 2. -/
theorem chi_two_three_le_five (H : Hypergraph n) (h : IsTIntersecting H 2) :
    ∃ c : Fin n → Fin 5, IsCStrongColoring H 3 c := by
  classical
  by_cases small : ∃ s, H.edge s ∧ s.length ≤ 4
  · obtain ⟨s,hs,sz⟩ := small
    exact transversal_colorable H s sz (fun e he => h e he s hs)
  let K : Hypergraph n := {
    edge := fun e => H.edge e ∧ ∀ f, H.edge f → f ⊆ e → e ⊆ f
    nodup := fun he => H.nodup he.1
    perm := fun p he => ⟨H.perm p he.1,fun f hf sub =>
      List.Subset.trans (fun _ hm => p.mem_iff.mpr hm) (he.2 f hf (fun _ hm => p.mem_iff.mpr (sub hm)))⟩ }
  have inter : IsTIntersecting K 2 := fun e he f hf => h e he.1 f hf.1
  have anti (e) (he : K.edge e) (f) (hf : K.edge f) (inc : e ⊆ f) := hf.2 e he.1 inc
  have subedge (e) (he : H.edge e) : ∃ s, K.edge s ∧ s ⊆ e := by
    obtain ⟨s,⟨hs,sub⟩,best⟩ := least_cost (P := fun s => H.edge s ∧ s ⊆ e) List.length e ⟨he,List.Subset.refl _⟩
    exact ⟨s,⟨hs,fun f hf inc => subset_back (H.nodup hf) inc (best f ⟨hf,List.Subset.trans inc sub⟩)⟩,sub⟩
  suffices result : ∃ c : Fin n → Fin 5, IsCStrongColoring K 3 c by
    obtain ⟨c,hc⟩ := result
    refine ⟨c,?_⟩
    intro e he p hp
    obtain ⟨s,hs,inc⟩ := subedge e he
    have sz : ¬s.length ≤ 4 := fun le => small ⟨s,hs.1,le⟩
    have := hc s hs p (List.Subset.trans (List.map_subset c inc) hp)
    omega
  by_cases has : ∃ A : Anchors n, (∀ k, K.edge (A k)) ∧ emptyMeet A
  · obtain ⟨A,edges,em⟩ := has
    exact empty_triple_color K inter anti A edges em
  by_cases nonempty : ∃ s, K.edge s
  · obtain ⟨s,hs⟩ := nonempty
    apply enlarge (k := 4) (by decide) (by decide)
    apply trace_extension K inter s hs (fun e he inc => anti e he s hs inc) _ (by decide) chi_one_two_le_three
    intro e he f hf
    let A (k : Fin 3) := if k = 0 then e else if k = 1 then f else s
    have edges (k) : K.edge (A k) := by dsimp [A]; split <;> first | assumption | split <;> assumption
    have ex : ∃ v, signature A v = 7 := Classical.byContradiction (fun neg => has
      ⟨A,edges,fun v hm => neg ⟨v,hm⟩⟩)
    obtain ⟨v,hv⟩ := ex
    have mem (k) : v ∈ A k := by simpa [sig_bit] using (mask_chars.2 _).2.mp hv k
    have inside : v ∈ trace (trace e f) s := trace_mem.mpr ⟨trace_mem.mpr ⟨mem 0,mem 1⟩,mem 2⟩
    exact List.length_pos_of_mem inside
  · exact ⟨fun _ => 0,fun e he => False.elim (nonempty ⟨e,he⟩)⟩

theorem common_vertex_six_colorable (H : Hypergraph n) (h : IsTIntersecting H 3)
    (v : Fin n) (hit : ∀ e, H.edge e → v ∈ e) :
    ∃ c : Fin n → Fin 6, IsCStrongColoring H 4 c := by
  apply ordered_transversal_bound H h [v] (by simp) (j := 1) _ (by decide) (by decide) 5 chi_two_three_le_five
  intro e he
  exact List.length_pos_of_mem (trace_mem.mpr ⟨hit e he,by simp⟩ : v ∈ trace e [v])

theorem one_cover_two_seven_colorable (H : Hypergraph n) (h : IsTIntersecting H 3)
    (T : List (Fin n)) (hT : T.Nodup) (len : T.length ≤ 2)
    (hit : ∀ e, H.edge e → 1 ≤ (trace e T).length) :
    ∃ c : Fin n → Fin 7, IsCStrongColoring H 4 c :=
  enlarge (by omega : T.length+5 ≤ 7) (by omega)
    (ordered_transversal_bound H h T hT hit (by decide) (by decide) 5 chi_two_three_le_five)

theorem triple_inter_ge_two_six_colorable (H : Hypergraph n) (h : IsTIntersecting H 3)
    (S : List (Fin n)) (hS : H.edge S)
    (minS : ∀ e, H.edge e → e ⊆ S → S ⊆ e)
    (triple : ∀ e, H.edge e → ∀ f, H.edge f → 2 ≤ (trace (trace e f) S).length) :
    ∃ c : Fin n → Fin 6, IsCStrongColoring H 4 c :=
  trace_extension H h S hS minS triple (by decide) chi_two_three_le_five

#print axioms chi_two_three_le_five
#print axioms common_vertex_six_colorable
#print axioms one_cover_two_seven_colorable
#print axioms triple_inter_ge_two_six_colorable

#print axioms two_cover_five_seven_colorable

#print axioms ordered_transversal_bound

end HypergraphColoring
