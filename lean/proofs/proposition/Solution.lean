import Target

open SimpleGraph Classical

theorem Subdivision.left_end {m : ℕ} (k : ℕ) (u v : Fin m) :
    pathVertex k u v 0 = Fin.castAdd k u := by simp [pathVertex]

theorem Subdivision.right_end {m : ℕ} (k : ℕ) (u v : Fin m) :
    pathVertex k u v (k + 1) = Fin.castAdd k v := by
  unfold pathVertex
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

theorem Subdivision.interior_value {m : ℕ} (k : ℕ) (u v : Fin m)
    (i : ℕ) (positive : 0 < i) (small : i ≤ k) :
    (pathVertex k u v i).val = m + (i - 1) := by
  simp [pathVertex, Nat.ne_of_gt positive, small]

theorem Subdivision.position_injective {m k : ℕ} {u v : Fin m} (uv : u ≠ v) :
    Function.Injective (fun i : Fin (k + 2) => pathVertex k u v i.val) := by
  intro i j equal
  have distinctValues : u.val ≠ v.val := fun h => uv (Fin.ext h)
  have classify (q : Fin (k + 2)) : q.val = 0 ∨ q.val = k + 1 ∨ 0 < q.val ∧ q.val ≤ k := by
    omega
  apply Fin.ext
  have values := congrArg Fin.val equal
  change (pathVertex k u v i.val).val = (pathVertex k u v j.val).val at values
  rcases classify i with iz | ie | ⟨ip, ik⟩ <;>
    rcases classify j with jz | je | ⟨jp, jk⟩
  · rw [iz, jz]
  · rw [iz, je, Subdivision.left_end, Subdivision.right_end] at values
    exact (distinctValues values).elim
  · rw [iz, Subdivision.left_end, Subdivision.interior_value k u v j.val jp jk] at values
    change u.val = _ at values
    omega
  · rw [ie, jz, Subdivision.left_end, Subdivision.right_end] at values
    exact (distinctValues values.symm).elim
  · rw [ie, je]
  · rw [ie, Subdivision.right_end, Subdivision.interior_value k u v j.val jp jk] at values
    change v.val = _ at values
    omega
  · rw [jz, Subdivision.left_end, Subdivision.interior_value k u v i.val ip ik] at values
    change _ = u.val at values
    omega
  · rw [je, Subdivision.right_end, Subdivision.interior_value k u v i.val ip ik] at values
    change _ = v.val at values
    omega
  · rw [Subdivision.interior_value k u v i.val ip ik,
      Subdivision.interior_value k u v j.val jp jk] at values
    omega

theorem Subdivision.step_adj {m k : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m}
    (uv : u ≠ v) (i : ℕ) (small : i ≤ k) :
    (subdivide G k u v).Adj (pathVertex k u v i) (pathVertex k u v (i+1)) := by
  refine ⟨Set.mem_union_right _ ⟨i, small, rfl⟩, ?_⟩
  intro eq
  have same : (⟨i, by omega⟩ : Fin (k+2)) = ⟨i+1, by omega⟩ :=
    Subdivision.position_injective uv eq
  have values := congrArg Fin.val same
  change i = i + 1 at values
  omega

theorem Subdivision.map_reachable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (adjacent : ∀ {a b}, G.Adj a b → H.Reachable (f a) (f b))
    {u v : V} (reachable : G.Reachable u v) : H.Reachable (f u) (f v) := by
  obtain ⟨path⟩ := reachable
  induction path with
  | nil => exact Reachable.rfl
  | cons head _ ih => exact (adjacent head).trans ih

def Subdivision.liftEdge {m : ℕ} (k : ℕ) : Sym2 (Fin m) ↪ Sym2 (Fin (m + k)) :=
  ⟨Sym2.map (Fin.castAdd k), Sym2.map.injective (Fin.castAdd_injective m k)⟩

def Subdivision.segmentEdge {m : ℕ} (k : ℕ) (u v : Fin m) (i : ℕ) : Sym2 (Fin (m + k)) :=
  s(pathVertex k u v i, pathVertex k u v (i + 1))

theorem Subdivision.segment_eq {m k : ℕ} {u v : Fin m} (uv : u ≠ v) {i j : ℕ}
    (hi : i ≤ k) (hj : j ≤ k)
    (eq : Subdivision.segmentEdge k u v i = Subdivision.segmentEdge k u v j) : i = j := by
  have injective := Subdivision.position_injective (m := m) (k := k) uv
  have values (a b : ℕ) (ha : a < k + 2) (hb : b < k + 2)
      (same : pathVertex k u v a = pathVertex k u v b) : a = b :=
    congrArg Fin.val (@injective ⟨a, ha⟩ ⟨b, hb⟩ same)
  rcases Sym2.eq_iff.mp eq with ⟨same, _⟩ | ⟨forward, backward⟩
  · exact values i j (by omega) (by omega) same
  · have e₁ := values i (j + 1) (by omega) (by omega) forward
    have e₂ := values (i + 1) j (by omega) (by omega) backward
    omega

theorem Subdivision.lift_not_segment {m k : ℕ} (positive : 1 ≤ k) (u v : Fin m)
    (e : Sym2 (Fin m)) (i : ℕ) (hi : i ≤ k) :
    Subdivision.liftEdge k e ≠ Subdivision.segmentEdge k u v i := by
  intro eq
  obtain ⟨a, b⟩ := e
  have interior (j : ℕ) (hj : 0 < j) (hk : j ≤ k) (x : Fin m)
      (same : Fin.castAdd k x = pathVertex k u v j) : False := by
    have val := congrArg Fin.val same
    rw [Subdivision.interior_value k u v j hj hk] at val
    change x.val = m + (j - 1) at val
    omega
  rcases Sym2.eq_iff.mp eq with ⟨first, second⟩ | ⟨first, second⟩
  · by_cases zero : i = 0
    · exact interior (i + 1) (by omega) (by omega) b second
    · exact interior i (by omega) hi a first
  · by_cases zero : i = 0
    · exact interior (i + 1) (by omega) (by omega) a first
    · exact interior i (by omega) hi b second

def Subdivision.collapse {m : ℕ} (k : ℕ) (u v : Fin m) (split : ℕ)
    (w : Fin (m + k)) : Fin m :=
  if inside : w.val < m then ⟨w.val, inside⟩ else if w.val - m < split then u else v

theorem Subdivision.collapse_lift {m : ℕ} (k : ℕ) (u v : Fin m) (split : ℕ) (a : Fin m) :
    Subdivision.collapse k u v split (Fin.castAdd k a) = a := by
  simp [Subdivision.collapse, a.isLt]

theorem Subdivision.collapse_position {m k : ℕ} {u v : Fin m}
    {split i : ℕ} (hs : split ≤ k) (hi : i ≤ k + 1) :
    Subdivision.collapse k u v split (pathVertex k u v i) = if i ≤ split then u else v := by
  by_cases zero : i = 0
  · subst i
    simp [Subdivision.left_end, Subdivision.collapse_lift]
  by_cases terminal : i = k + 1
  · subst i
    simp [Subdivision.right_end, Subdivision.collapse_lift, show ¬ k + 1 ≤ split by omega]
  have value := Subdivision.interior_value k u v i (by omega) (by omega)
  unfold Subdivision.collapse
  rw [dite_eq_right (show ¬ (pathVertex k u v i).val < m by rw [value]; omega), value]
  by_cases cut : i ≤ split
  · simp [cut, show i - 1 < split by omega]
  · simp [cut, show ¬ i - 1 < split by omega]

theorem Subdivision.chain_reachable {m k : ℕ} {u v : Fin m} {H : SimpleGraph (Fin (m + k))}
    (edges : ∀ i ≤ k, H.Adj (pathVertex k u v i) (pathVertex k u v (i + 1))) :
    H.Reachable (Fin.castAdd k u) (Fin.castAdd k v) := by
  have startTo (j : ℕ) (bound : j ≤ k + 1) :
      H.Reachable (pathVertex k u v 0) (pathVertex k u v j) := by
    induction j with
    | zero => exact Reachable.rfl
    | succ j ih => exact (ih (by omega)).trans ((edges j (by omega)).reachable)
  rw [← Subdivision.left_end k u v, ← Subdivision.right_end k u v]
  exact startTo (k + 1) le_rfl

theorem Subdivision.reachable_relabel {V : Type} {G : SimpleGraph V} {a b c d : V}
    (equal : s(a, b) = s(c, d)) (reachable : G.Reachable c d) : G.Reachable a b := by
  rcases Sym2.eq_iff.mp equal with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact reachable
  · exact reachable.symm

theorem Subdivision.reachable_comparison {m k : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m}
    (uv : G.Adj u v) (positive : 1 ≤ k)
    (removed : Sym2 (Fin m)) (removedNew : Sym2 (Fin (m + k)))
    (split : ℕ) (bounded : split ≤ k)
    (corresponds : (removed = s(u, v) ∧ removedNew = Subdivision.segmentEdge k u v split) ∨
      (removed ≠ s(u, v) ∧ removedNew = Subdivision.liftEdge k removed))
    (a b : Fin m) :
    ((subdivide G k u v).deleteEdges {removedNew}).Reachable
        (Fin.castAdd k a) (Fin.castAdd k b) ↔
      (G.deleteEdges {removed}).Reachable a b := by
  let new := (subdivide G k u v).deleteEdges {removedNew}
  let old := G.deleteEdges {removed}
  let collapse := Subdivision.collapse k u v split
  have projects {x y : Fin (m + k)} (adj : new.Adj x y) :
      old.Reachable (collapse x) (collapse y) := by
    obtain ⟨subdivided, survives⟩ := deleteEdges_adj.mp adj
    have keeps : s(x, y) ≠ removedNew := survives
    rcases subdivided.1 with ⟨c, d, cd, different, copied⟩ | ⟨i, within, onChain⟩
    · have projected : s(collapse x, collapse y) = s(c, d) := by
        have result := congrArg (Sym2.map collapse) copied
        simpa only [Sym2.map_mk, collapse, Subdivision.collapse_lift] using result
      have survivesOld : s(c, d) ≠ removed := by
        rcases corresponds with ⟨rfl, _⟩ | ⟨_, copiedRemoved⟩
        · exact different
        · intro eq
          apply keeps
          rw [copied, copiedRemoved, ← eq]
          rfl
      exact Subdivision.reachable_relabel projected (deleteEdges_adj.mpr ⟨cd, survivesOld⟩).reachable
    · have projected : s(collapse x, collapse y) =
          s(collapse (pathVertex k u v i), collapse (pathVertex k u v (i + 1))) :=
        congrArg (Sym2.map collapse) onChain
      simp only [collapse, Subdivision.collapse_position bounded (by omega : i ≤ k + 1),
        Subdivision.collapse_position bounded (by omega : i + 1 ≤ k + 1)] at projected
      apply Subdivision.reachable_relabel projected
      rcases lt_trichotomy i split with below | rfl | above
      · simp [below.le, show i + 1 ≤ split by omega, Reachable.rfl]
      · have survivesOld : s(u, v) ≠ removed := by
          rcases corresponds with ⟨_, deleted⟩ | ⟨different, _⟩
          · exact (keeps (onChain.trans deleted.symm)).elim
          · exact different.symm
        simp only [le_rfl, ite_true, show ¬i + 1 ≤ i by omega, ite_false]
        exact (deleteEdges_adj.mpr ⟨uv, survivesOld⟩).reachable
      · simp [Nat.not_le.mpr above, show ¬ i + 1 ≤ split by omega, Reachable.rfl]
  have lifts {x y : Fin m} (adj : old.Adj x y) :
      new.Reachable (Fin.castAdd k x) (Fin.castAdd k y) := by
    obtain ⟨original, kept⟩ := deleteEdges_adj.mp adj
    by_cases replaced : s(x, y) = s(u, v)
    · apply Subdivision.reachable_relabel (congrArg (Subdivision.liftEdge k) replaced)
      apply Subdivision.chain_reachable
      intro i hi
      apply deleteEdges_adj.mpr
      refine ⟨Subdivision.step_adj uv.ne i hi, ?_⟩
      rcases corresponds with ⟨rfl, _⟩ | ⟨_, hNew⟩
      · exact (kept replaced).elim
      · rw [hNew]
        exact (Subdivision.lift_not_segment positive u v removed i hi).symm
    · have newAdj : (subdivide G k u v).Adj (Fin.castAdd k x) (Fin.castAdd k y) :=
        ⟨Set.mem_union_left _ ⟨x, y, original, replaced, rfl⟩, (Fin.castAdd_injective m k).ne original.ne⟩
      have stillThere : s(Fin.castAdd k x, Fin.castAdd k y) ≠ removedNew := by
        rcases corresponds with ⟨_, hNew⟩ | ⟨_, hNew⟩
        · rw [hNew]
          exact Subdivision.lift_not_segment positive u v s(x, y) split bounded
        · intro same
          exact kept ((Subdivision.liftEdge k).injective (same.trans hNew))
      exact (deleteEdges_adj.mpr ⟨newAdj, stillThere⟩).reachable
  constructor
  · intro reachable
    have transfer := Subdivision.map_reachable collapse projects reachable
    simpa only [collapse, Subdivision.collapse_lift] using transfer
  · exact Subdivision.map_reachable (Fin.castAdd k) lifts

theorem Subdivision.edge_decomposition {m k : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m}
    {e : Sym2 (Fin (m+k))} (inGraph : e ∈ (subdivide G k u v).edgeSet) :
    (∃ d ∈ G.edgeSet, d ≠ s(u, v) ∧ e = Subdivision.liftEdge k d) ∨
      ∃ i ≤ k, e = Subdivision.segmentEdge k u v i := by
  obtain ⟨a,b⟩ := e
  change (subdivide G k u v).Adj a b at inGraph
  rcases inGraph.1 with ⟨x, y, adjacent, different, images⟩ | ⟨i, inside, step⟩
  · exact Or.inl ⟨s(x, y), adjacent, different, images⟩
  · exact Or.inr ⟨i, inside, step⟩

theorem Subdivision.lift_mem {m k : ℕ} {G : SimpleGraph (Fin m)} {u v : Fin m}
    {d : Sym2 (Fin m)} (edge : d ∈ G.edgeSet) (different : d ≠ s(u, v)) :
    Subdivision.liftEdge k d ∈ (subdivide G k u v).edgeSet := by
  obtain ⟨x, y⟩ := d
  change (subdivide G k u v).Adj (Fin.castAdd k x) (Fin.castAdd k y)
  exact ⟨Set.mem_union_left _ ⟨x, y, edge, different, rfl⟩,
    (Fin.castAdd_injective m k).ne (show G.Adj x y from edge).ne⟩

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro m k G len u v c lenNew _ _ uv positive _ total retainWeight segmentWeight A _
  let H := subdivide G k u v
  let oldCut := Finset.univ.filter (fun e : Sym2 (Fin m) =>
    e ∈ G.edgeSet ∧ ∃ a ∈ A, ∃ b ∈ A, ¬ (G.deleteEdges {e}).Reachable a b)
  let newCut := Finset.univ.filter (fun e : Sym2 (Fin (m+k)) =>
    e ∈ H.edgeSet ∧ ∃ a ∈ A.image (Fin.castAdd k), ∃ b ∈ A.image (Fin.castAdd k),
      ¬ (H.deleteEdges {e}).Reachable a b)
  let base := s(u, v)
  let retained := (oldCut.erase base).map (Subdivision.liftEdge k)
  let segments := (Finset.range (k + 1)).image (Subdivision.segmentEdge k u v)
  let included := if base ∈ oldCut then segments else ∅
  have insideNew (e : Sym2 (Fin (m+k))) :
      e ∈ newCut ↔ e ∈ H.edgeSet ∧
        ∃ a ∈ A, ∃ b ∈ A, ¬ (H.deleteEdges {e}).Reachable (Fin.castAdd k a) (Fin.castAdd k b) := by
    simp only [newCut, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨edge, a, inA, b, inB, separate⟩
      obtain ⟨a, originalA, rfl⟩ := Finset.mem_image.mp inA
      obtain ⟨b, originalB, rfl⟩ := Finset.mem_image.mp inB
      exact ⟨edge, a, originalA, b, originalB, separate⟩
    · rintro ⟨edge, a, inA, b, inB, separate⟩
      exact ⟨edge, _, Finset.mem_image_of_mem _ inA, _, Finset.mem_image_of_mem _ inB, separate⟩
  have insideOld (e : Sym2 (Fin m)) :
      e ∈ oldCut ↔ e ∈ G.edgeSet ∧ ∃ a ∈ A, ∃ b ∈ A, ¬ (G.deleteEdges {e}).Reachable a b := by
    simp only [oldCut, Finset.mem_filter, Finset.mem_univ, true_and]
  have unchanged (d : Sym2 (Fin m)) (other : d ≠ base) (a b : Fin m) :=
    Subdivision.reachable_comparison uv positive d (Subdivision.liftEdge k d) k le_rfl
      (Or.inr ⟨other, rfl⟩) a b
  have onPath (i : ℕ) (hi : i ≤ k) (a b : Fin m) :=
    Subdivision.reachable_comparison uv positive base (Subdivision.segmentEdge k u v i) i hi
      (Or.inl ⟨rfl, rfl⟩) a b
  have decomposition : newCut = retained ∪ included := by
    apply Finset.ext
    intro e
    constructor
    · intro inCut
      obtain ⟨edge, a, ha, b, hb, separated⟩ := (insideNew e).mp inCut
      rcases Subdivision.edge_decomposition edge with ⟨d, oldEdge, other, rfl⟩ | ⟨i, hi, rfl⟩
      · have oldSeparate := fun h => separated ((unchanged d other a b).mpr h)
        exact Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨d, Finset.mem_erase.mpr ⟨other, (insideOld _).mpr ⟨oldEdge, a, ha, b, hb, oldSeparate⟩⟩, rfl⟩)
      · have oldSeparate := fun h => separated ((onPath i hi a b).mpr h)
        have includes : base ∈ oldCut := (insideOld _).mpr ⟨uv, a, ha, b, hb, oldSeparate⟩
        apply Finset.mem_union_right
        simp only [included, includes, ite_true, segments]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    · intro member
      rcases Finset.mem_union.mp member with copied | path
      · obtain ⟨d, inOld, rfl⟩ := Finset.mem_map.mp copied
        obtain ⟨other, oldCutMem⟩ := Finset.mem_erase.mp inOld
        obtain ⟨oldEdge, a, ha, b, hb, separates⟩ := (insideOld _).mp oldCutMem
        exact (insideNew _).mpr ⟨Subdivision.lift_mem oldEdge other,
          a, ha, b, hb, fun h => separates ((unchanged d other a b).mp h)⟩
      · by_cases includes : base ∈ oldCut
        · simp only [included, includes, ite_true, segments] at path
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp path
          have bounded : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          obtain ⟨_, a, ha, b, hb, separated⟩ := (insideOld _).mp includes
          exact (insideNew _).mpr ⟨Subdivision.step_adj uv.ne i bounded,
            a, ha, b, hb, fun h => separated ((onPath i bounded a b).mp h)⟩
        · simp [included, includes] at path
  have disjoint : Disjoint retained included := by
    apply Finset.disjoint_left.mpr
    intro e copied path
    obtain ⟨d, _, rfl⟩ := Finset.mem_map.mp copied
    by_cases includes : base ∈ oldCut
    · simp only [included, includes, ite_true, segments] at path
      obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp path
      exact Subdivision.lift_not_segment positive u v d i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) eq.symm
    · simp [included, includes] at path
  have sumRetained : (∑ e ∈ retained, lenNew e) = ∑ e ∈ oldCut.erase base, len e := by
    dsimp only [retained]
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨different, inOld⟩ := Finset.mem_erase.mp he
    have edge := ((insideOld e).mp inOld).1
    obtain ⟨a, b⟩ := e
    exact retainWeight a b edge different
  have sumSegments : (∑ e ∈ segments, lenNew e) = len base := by
    dsimp only [segments]
    rw [Finset.sum_image (fun i hi j hj eq =>
      Subdivision.segment_eq uv.ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) eq)]
    calc
      _ = ∑ i ∈ Finset.range (k + 1), c i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact segmentWeight i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = len base := total
  change (∑ e ∈ newCut, lenNew e) = ∑ e ∈ oldCut, len e
  rw [decomposition, Finset.sum_union disjoint, sumRetained]
  by_cases includes : base ∈ oldCut
  · simp only [included, includes, ite_true, sumSegments]
    exact Finset.sum_erase_add _ len includes
  · simp [included, includes, Finset.erase_eq_of_notMem]
