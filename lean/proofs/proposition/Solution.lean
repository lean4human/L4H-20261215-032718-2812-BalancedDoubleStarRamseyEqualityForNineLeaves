import Target

/-!
A three-colouring of K20 with no copy of D(9,9) whose edges omit a colour.

Vertex `x` of `Fin 20` has base `x % 14`. The edge between `x` and `y` takes
the colour of their bases in the fourteen-vertex colouring `witnessTable` of
the trureturing module
`D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.lean`
(Apache-2.0, commit 1c00a7cd62354874251d1caf1812b7e169b7e0b3). Its diagonal
is 0, so two vertices with the same base get colour 0. This is the blow-up
colouring of `BlowupLowerBound.lean` in the same directory, taken at 20
vertices.

`DS.step` checks on the fourteen bases that, for every colour `c`, two bases
whose colour is not `c` have a third base meeting both in colour `c`.
`DS.lift` carries this to the blow-up. A copy omitting colour `c` joins its two
centres by an edge of another colour, so they have a common `c`-neighbour.
It is neither a centre nor a leaf, because each leaf meets its centre by an
edge of another colour. A copy uses all 20 vertices, so no such copy exists.
-/

/-- Rows of the fourteen-vertex colouring from trureturing `SixLeafWitness`. -/
def DS.table : List (List (Fin 3)) :=
  [[0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2],
   [0, 0, 0, 0, 0, 1, 2, 2, 2, 0, 1, 1, 1, 2],
   [0, 0, 0, 2, 2, 0, 1, 1, 2, 1, 0, 1, 2, 0],
   [0, 0, 2, 0, 2, 0, 1, 2, 0, 1, 2, 0, 1, 1],
   [0, 0, 2, 2, 0, 1, 0, 0, 1, 1, 1, 2, 0, 2],
   [1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 2, 2, 2, 2],
   [1, 2, 1, 1, 0, 0, 0, 2, 2, 0, 1, 0, 2, 2],
   [1, 2, 1, 2, 0, 1, 2, 0, 0, 0, 0, 2, 1, 1],
   [1, 2, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 0, 1],
   [2, 0, 1, 1, 1, 1, 0, 0, 2, 0, 2, 2, 1, 0],
   [2, 1, 0, 2, 1, 2, 1, 0, 2, 2, 0, 0, 0, 1],
   [2, 1, 1, 0, 2, 2, 0, 2, 1, 2, 0, 0, 1, 0],
   [2, 1, 2, 1, 0, 2, 2, 1, 0, 1, 0, 1, 0, 0],
   [2, 2, 0, 1, 2, 2, 2, 1, 1, 0, 1, 0, 0, 0]]

/-- The colour between two of the fourteen bases. -/
def DS.T (u v : Fin 14) : Fin 3 := (DS.table.getD u.val []).getD v.val 0

theorem DS.T_comm : ∀ u v : Fin 14, DS.T u v = DS.T v u := by
  decide

/-- Two bases whose colour is not `c` have a third base meeting both in colour `c`. -/
theorem DS.step : ∀ (c : Fin 3) (u v : Fin 14), DS.T u v ≠ c →
    ∃ w : Fin 14, w ≠ u ∧ w ≠ v ∧ DS.T u w = c ∧ DS.T v w = c := by
  decide

/-- The base of a vertex. -/
def DS.base {n : Nat} (x : Fin n) : Fin 14 := ⟨x.val % 14, Nat.mod_lt _ (by decide)⟩

/-- The blow-up colour of the edge between two vertices. -/
def DS.col {n : Nat} (x y : Fin n) : Fin 3 := DS.T (DS.base x) (DS.base y)

theorem DS.col_comm {n : Nat} (x y : Fin n) : DS.col x y = DS.col y x := DS.T_comm _ _

/-- The blow-up colouring of the complete graph on `Fin n`. -/
def DS.colouring (n : Nat) : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 3) :=
  SimpleGraph.EdgeLabeling.mk (fun x y _ => DS.col x y) (fun x y _ => DS.col_comm y x)

theorem DS.adj_iff {n : Nat} (c : Fin 3) (x y : Fin n) :
    ((DS.colouring n).labelGraph c).Adj x y ↔ x ≠ y ∧ DS.col x y = c := by
  rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
  exact ⟨fun ⟨h, hc⟩ => ⟨h, hc⟩, fun ⟨h, hc⟩ => ⟨h, hc⟩⟩

/-- Every pair whose colour is not `c` has a common `c`-neighbour in the blow-up. -/
theorem DS.lift {n : Nat} (h14 : 14 ≤ n) (c : Fin 3) (x y : Fin n) (h : DS.col x y ≠ c) :
    ∃ z : Fin n, z ≠ x ∧ z ≠ y ∧ DS.col x z = c ∧ DS.col y z = c := by
  obtain ⟨w, hwx, hwy, hx, hy⟩ := DS.step c (DS.base x) (DS.base y) h
  have hz : DS.base (⟨w.val, by omega⟩ : Fin n) = w := Fin.ext (Nat.mod_eq_of_lt w.isLt)
  refine ⟨⟨w.val, by omega⟩, fun he => hwx ?_, fun he => hwy ?_, ?_, ?_⟩
  · rw [← hz, he]
  · rw [← hz, he]
  · unfold DS.col
    rw [hz]
    exact hx
  · unfold DS.col
    rw [hz]
    exact hy

/-- No copy of the double star on all `n` vertices avoids colour `c`. -/
theorem DS.no_copy {a n : Nat} (h14 : 14 ≤ n) (c : Fin 3) (f : (Bool ⊕ (Fin a ⊕ Fin a)) ≃ Fin n)
    (h0 : DS.col (f (.inl false)) (f (.inl true)) ≠ c)
    (h1 : ∀ i, DS.col (f (.inl false)) (f (.inr (.inl i))) ≠ c)
    (h2 : ∀ i, DS.col (f (.inl true)) (f (.inr (.inr i))) ≠ c) : False := by
  obtain ⟨z, hzx, hzy, hxz, hyz⟩ := DS.lift h14 c _ _ h0
  have hz := f.apply_symm_apply z
  rcases hu : f.symm z with (b | (j | j))
  · rw [hu] at hz
    cases b
    · exact hzx hz.symm
    · exact hzy hz.symm
  · rw [hu] at hz
    exact h1 j (by rw [hz]; exact hxz)
  · rw [hu] at hz
    exact h2 j (by rw [hz]; exact hyz)

theorem DS.avoid_compl {n : Nat} {c : Fin 3} {x y : Fin n}
    (H : (((DS.colouring n).labelGraph c)ᶜ).Adj x y) : DS.col x y ≠ c := by
  rw [SimpleGraph.compl_adj] at H
  exact fun hc => H.2 ((DS.adj_iff c x y).mpr ⟨H.1, hc⟩)

theorem DS.avoid_not {n : Nat} {c : Fin 3} {x y : Fin n} (hne : x ≠ y)
    (H : ¬ ((DS.colouring n).labelGraph c).Adj x y) : DS.col x y ≠ c :=
  fun hc => H ((DS.adj_iff c x y).mpr ⟨hne, hc⟩)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨c, f, hf⟩ := h (DS.colouring 20)
  exact DS.no_copy (by decide) c f
    (DS.avoid_compl (hf ((SimpleGraph.map_adj_apply (a := Sum.inl false)
      (b := Sum.inl true)).mpr Bool.false_ne_true)))
    (fun i => DS.avoid_compl (hf ((SimpleGraph.map_adj_apply (a := Sum.inl false)
      (b := Sum.inr (Sum.inl i))).mpr rfl)))
    (fun i => DS.avoid_compl (hf ((SimpleGraph.map_adj_apply (a := Sum.inl true)
      (b := Sum.inr (Sum.inr i))).mpr rfl)))
