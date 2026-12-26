import Erdos917.GridCore

/-!
# A fixed color pattern on the three parts

Choose a single family of deletion maps for all ordered edges. For
the six-coloring, recolor one endpoint of the deletion between the
two spare vertices. Removing those vertices from the triangle family
gives constant values for all six color coordinates.
-/

namespace Erdos917.Triple
open SimpleGraph

variable {n : ℕ} {A I : Type} {G : SimpleGraph (Fin n)}

theorem commonColor (T : Triple G A (Option I)) :
    ∃ c : Fin n → Fin 6,
      (∀ u v, G.Adj u v → c u ≠ c v) ∧
      (∀ i : I, c (T.x (some i)) = 1) ∧ (∀ j : I, c (T.y (some j)) = 2) ∧
      ∀ a, c (T.z a) = 0 := by
  classical
  obtain ⟨f,hf,hz,hx,hy⟩ := T.delXY none none
  refine ⟨liftColor (T.x none) f,fun _ _ h => hf.lift h,?_,?_,?_⟩
  · intro i
    have ne : T.x (some i) ≠ T.x none := T.xi.ne (by simp)
    rw [liftColor, if_neg ne, hx _ (by simp)]
    rfl
  · intro j
    rw [liftColor, if_neg (T.xy none (some j)).ne.symm, hy _ (by simp)]
    rfl
  · intro a
    rw [liftColor, if_neg (T.xz none a).ne.symm, hz]
    rfl

private theorem oneMap (T : Triple G A I) (crit : EdgeCritical G 5) (u v : Fin n) :
    ∃ f : Fin n → Fin 5, (G.Adj u v → ProperOff G u v f) ∧
      (∀ i j, u = T.x i → v = T.y j → ∀ a, f (T.z a) = 0) ∧
      (∀ i a, u = T.x i → v = T.z a → ∀ j, f (T.y j) = 2) ∧
      (∀ j a, u = T.y j → v = T.z a → ∀ i, f (T.x i) = 1) := by
  by_cases ha : ∃ i j, u = T.x i ∧ v = T.y j
  · obtain ⟨i,j,rfl,rfl⟩ := ha
    obtain ⟨f,hf,hz,_⟩ := T.delXY i j
    exact ⟨f,fun _ => hf,fun _ _ _ _ => hz,
      fun _ a _ eq => ((T.yz j a).ne eq).elim,
      fun _ a _ eq => ((T.yz j a).ne eq).elim⟩
  by_cases hb : ∃ i a, u = T.x i ∧ v = T.z a
  · obtain ⟨i,a,rfl,rfl⟩ := hb
    obtain ⟨f,hf,hy⟩ := T.delXZ i a
    exact ⟨f,fun _ => hf,fun _ j _ eq => ((T.yz j a).ne eq.symm).elim,
      fun _ _ _ _ => hy,fun j _ eq _ => ((T.xy i j).ne eq).elim⟩
  by_cases hc : ∃ j a, u = T.y j ∧ v = T.z a
  · obtain ⟨j,a,rfl,rfl⟩ := hc
    obtain ⟨f,hf,hx⟩ := T.delYZ j a
    exact ⟨f,fun _ => hf,fun i _ eq _ => ((T.xy i j).ne eq.symm).elim,
      fun i _ eq _ => ((T.xy i j).ne eq.symm).elim,fun _ _ _ _ => hx⟩
  obtain ⟨w,hw⟩ := crit.deletionWitnesses
  exact ⟨w u v,fun e => (hw e).1,
    fun i j e e' => (ha ⟨i,j,e,e'⟩).elim,
    fun i a e e' => (hb ⟨i,a,e,e'⟩).elim,
    fun j a e e' => (hc ⟨j,a,e,e'⟩).elim⟩

/-- One simultaneous choice of all the ordered deletion maps, with
the three prescribed values on opposite vertices. -/
theorem commonMaps (T : Triple G A I) (crit : EdgeCritical G 5) :
    ∃ w : Fin n → Fin n → Fin n → Fin 5,
      (∀ u v x y, G.Adj u v → G.Adj x y → s(x,y) ≠ s(u,v) → w u v x ≠ w u v y) ∧
      (∀ i j a, w (T.x i) (T.y j) (T.z a) = 0) ∧
      (∀ i a j, w (T.x i) (T.z a) (T.y j) = 2) ∧
      (∀ j a i, w (T.y j) (T.z a) (T.x i) = 1) := by
  choose w hw using T.oneMap crit
  exact ⟨w,fun u v _ _ huv hxy ne eq => ne ((hw u v).1 huv hxy eq),
    fun i j => (hw _ _).2.1 i j rfl rfl,
    fun i a => (hw _ _).2.2.1 i a rfl rfl,
    fun j a => (hw _ _).2.2.2 j a rfl rfl⟩

end Erdos917.Triple
