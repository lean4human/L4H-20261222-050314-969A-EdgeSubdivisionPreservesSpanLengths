import Mathlib

open Classical

/-- The leaves of a graph on `Fin m`: the vertices with exactly one neighbour. -/
noncomputable def leafSet {m : ℕ} (G : SimpleGraph (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun v => (G.neighborSet v).ncard = 1

/-- The span length of a vertex set `A`: the total length of the edges `e` of `G` such that
`A` meets both components of `G` with `e` deleted, that is, the length of the smallest
subtree containing `A`. It is zero when `A` has at most one vertex. -/
noncomputable def spanLength {m : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ)
    (A : Finset (Fin m)) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin m) =>
      e ∈ G.edgeSet ∧ ∃ a ∈ A, ∃ b ∈ A, ¬ (G.deleteEdges {e}).Reachable a b), len e

/-- `W k` for a listing `f` of the leaves: the span length of the first `k` listed leaves. -/
noncomputable def spanAfter {m n : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ)
    (f : Fin n → Fin m) (k : ℕ) : ℝ :=
  spanLength G len ((Finset.univ.filter fun i : Fin n => i.val < k).image f)

/-- The record `(W 2, ..., W n)` of a listing `f` of the `n` leaves, as a list of length `n - 1`. -/
noncomputable def lengthRecord {m n : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ)
    (f : Fin n → Fin m) : List ℝ :=
  List.ofFn fun j : Fin (n - 1) => spanAfter G len f (j.val + 2)

/-- The listings of the leaves in some order: the injective maps from `Fin n` to the leaves,
where `n` is the number of leaves. -/
noncomputable def leafListings {m : ℕ} (G : SimpleGraph (Fin m)) :
    Finset (Fin (leafSet G).card → Fin m) :=
  Finset.univ.filter fun f => Function.Injective f ∧ ∀ i, f i ∈ leafSet G

/-- The length law: the probability that a uniformly random listing of the leaves produces
the record `x`. This is the joint distribution of `(W 2, ..., W n)`. -/
noncomputable def lengthLaw {m : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ)
    (x : List ℝ) : ℝ :=
  (((leafListings G).filter fun f => lengthRecord G len f = x).card : ℝ) /
    ((leafListings G).card : ℝ)

/-- Position `i` on the path that replaces the edge from `u` to `v` when `k` new vertices are
inserted: `u` at position zero, the new vertex `m + (i - 1)` at positions one to `k`, and `v`
at position `k + 1` and beyond. -/
def pathVertex {m : ℕ} (k : ℕ) (u v : Fin m) (i : ℕ) : Fin (m + k) :=
  if h₀ : i = 0 then Fin.castAdd k u
  else if hk : i ≤ k then Fin.natAdd m ⟨i - 1, by omega⟩
  else Fin.castAdd k v

/-- The graph obtained from `G` by replacing its edge from `u` to `v` with a path through `k`
new vertices. The original vertices are embedded by `Fin.castAdd k`. -/
def subdivide {m : ℕ} (G : SimpleGraph (Fin m)) (k : ℕ) (u v : Fin m) :
    SimpleGraph (Fin (m + k)) :=
  SimpleGraph.fromEdgeSet
    ({e | ∃ a b, G.Adj a b ∧ s(a, b) ≠ s(u, v) ∧ e = s(Fin.castAdd k a, Fin.castAdd k b)} ∪
      {e | ∃ i ≤ k, e = s(pathVertex k u v i, pathVertex k u v (i + 1))})

/-- Subdividing an edge of a tree into shorter edges leaves the span length of every set of
leaves unchanged. -/
def wishpool_target_prop : Prop :=
  ∀ (m k : ℕ) (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ) (u v : Fin m)
    (c : ℕ → ℝ) (len' : Sym2 (Fin (m + k)) → ℝ),
    G.IsTree → (∀ e ∈ G.edgeSet, 0 < len e) → G.Adj u v → 1 ≤ k →
    (∀ i ≤ k, 0 < c i) → ∑ i ∈ Finset.range (k + 1), c i = len s(u, v) →
    (∀ a b, G.Adj a b → s(a, b) ≠ s(u, v) →
      len' s(Fin.castAdd k a, Fin.castAdd k b) = len s(a, b)) →
    (∀ i ≤ k, len' s(pathVertex k u v i, pathVertex k u v (i + 1)) = c i) →
    ∀ A ⊆ leafSet G, spanLength (subdivide G k u v) len' (A.image (Fin.castAdd k)) =
      spanLength G len A
