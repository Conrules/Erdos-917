import Erdos917.Extremal

/-!
# Allowing isolated vertices

The weaker edge condition gives exactly the running maximum of the
strict extremal numbers. We use an embedding for padding, and the
critical core for the opposite implication.
-/

namespace Erdos917
open SimpleGraph Finset Filter Asymptotics
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {m : ℕ}

theorem EdgeCritical.pad (g : EdgeCritical G 5) (i : V ↪ W) :
    EdgeCritical (G.map i) 5 := by
  refine ⟨g.colorable.map i,?_,?_⟩
  · rintro ⟨c⟩
    exact g.obstructed ⟨Coloring.mk (c ∘ i) (fun h => c.valid (map_adj_apply.mpr h))⟩
  intro u v uv
  obtain ⟨x,y,xy,rfl,rfl⟩ := (map_adj i G u v).mp uv
  apply Colorable.mono_left _ ((g.erase xy).map i)
  intro a b ab
  obtain ⟨e,ne⟩ := deleteEdges_adj.mp ab
  obtain ⟨z,w,zw,rfl,rfl⟩ := (map_adj i G a b).mp e
  apply map_adj_apply.mpr
  refine deleteEdges_adj.mpr ⟨zw,?_⟩
  intro eq
  apply ne
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact Sym2.eq_swap

theorem Core.map_graph (K : Core G m) (g : EdgeCritical G 5) :
    K.graph.map K.into = G := by
  ext x y
  rw [map_adj]
  constructor
  · rintro ⟨u,v,e,rfl,rfl⟩
    exact K.sub e
  intro e
  obtain ⟨hx,hy,adj⟩ := K.keep e (g.erase e)
  exact ⟨_,_,adj,hx,hy⟩

theorem Core.same_size (K : Core G m) (g : EdgeCritical G 5) :
    G.edgeSet.ncard = K.graph.edgeSet.ncard := by
  conv_lhs => rw [← K.map_graph g,edgeSet_map]
  exact Set.ncard_image_of_injective _ K.into.sym2Map.injective

noncomputable def edgeMaximum (n : ℕ) : ℕ :=
  sSup {e : ℕ | ∃ G : SimpleGraph (Fin n), EdgeCritical G 5 ∧ G.edgeSet.ncard = e}

theorem le_edgeMaximum {n : ℕ} {H : SimpleGraph (Fin n)} (h : EdgeCritical H 5) :
    H.edgeSet.ncard ≤ edgeMaximum n := by
  apply le_csSup _ (show H.edgeSet.ncard ∈ {e : ℕ | ∃ K : SimpleGraph (Fin n),
    EdgeCritical K 5 ∧ K.edgeSet.ncard = e} from ⟨H,h,rfl⟩)
  refine ⟨Nat.card (Sym2 (Fin n)),?_⟩
  rintro e ⟨K,_,rfl⟩
  exact Set.ncard_le_card _

theorem edgeMaximum_eq (n : ℕ) :
    edgeMaximum n = (range (n+1)).sup sixMaximum := by
  apply le_antisymm
  · unfold edgeMaximum
    apply csSup_le'
    rintro e ⟨H,h,rfl⟩
    obtain ⟨k,hk,⟨K⟩⟩ := exists_core h.obstructed
    rw [Fintype.card_fin] at hk
    rw [K.same_size h]
    exact (le_sixMaximum K.strict).trans (le_sup (f := sixMaximum) (mem_range.mpr (by omega)))
  apply Finset.sup_le
  intro k hk
  have kn := Nat.le_of_lt_succ (mem_range.mp hk)
  unfold sixMaximum
  apply csSup_le'
  rintro e ⟨H,h,rfl⟩
  let i := Fin.castLEEmb kn
  have ec := StrictCritical.edgeCritical (k:=5) h
  have bound := le_edgeMaximum (ec.pad i)
  rwa [edgeSet_map,Set.ncard_image_of_injective _ i.sym2Map.injective] at bound

theorem strict_le_running {m n : ℕ} (h : m ≤ n) : sixMaximum m ≤ edgeMaximum n := by
  rw [edgeMaximum_eq]
  exact le_sup (f := sixMaximum) (mem_range.mpr (by omega))

theorem running_upper_iff {c : ℝ} (hc : 0 ≤ c) :
    StrictUpper c ↔ ∀ y > c, ∀ᶠ n : ℕ in atTop, (edgeMaximum n : ℝ) / (n : ℝ)^2 < y := by
  rw [strictUpper_iff]
  constructor
  · intro h y hy
    have pos : 0 < y := lt_of_le_of_lt hc hy
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h y hy)
    obtain ⟨K,hK⟩ := exists_nat_gt ((edgeMaximum N : ℝ)/y)
    filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 1] with n hn hn1
    have one : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have p : (0:ℝ) < n := by linarith
    apply (div_lt_iff₀ (sq_pos_of_pos p)).mpr
    obtain ⟨m,hm,eq⟩ := (range (n+1)).exists_mem_eq_sup (by simp) sixMaximum
    have mn : m ≤ n := Nat.le_of_lt_succ (mem_range.mp hm)
    rw [edgeMaximum_eq,eq]
    by_cases small : m ≤ N
    · have lim := (div_lt_iff₀ pos).mp (hK.trans_le (Nat.cast_le.mpr hn))
      have raw : (sixMaximum m : ℝ) ≤ edgeMaximum N := Nat.cast_le.mpr (strict_le_running small)
      have step : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
      linarith only [raw,lim,mul_le_mul_of_nonneg_left step pos.le]
    have pm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have raw := (div_lt_iff₀ (sq_pos_of_pos pm)).mp (hN m (by omega))
    exact raw.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ pm.le (Nat.cast_le.mpr mn) 2) pos.le)
  intro h y hy
  filter_upwards [h y hy] with n hn
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (strict_le_running (le_refl n))) (sq_nonneg _)) hn

/-- Both readings of the question have the same answer. -/
theorem edge_asymptotic_iff :
    ((fun n : ℕ => (edgeMaximum n : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ)^2 / 4)) ↔
    SixAsymptotic := by
  rw [asymptotic_iff_upper edgeMaximum (fun n => strict_le_running (le_refl n)),sixAsymptotic_iff]
  exact (running_upper_iff (by norm_num)).symm

end Erdos917