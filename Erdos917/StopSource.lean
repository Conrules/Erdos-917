import Erdos917.StopHit

/-!
# A terminal charge from a shortened recoloring
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q : V} {i j k l a b : Fin 4} {f : V → Fin 5} {g : Fin 4 → Fin 5}

structure QuickSource (G F : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4)
    (z : V) (j : Fin 4) : Prop where
  miss : j ∈ labels F v z
  diff : k ≠ j
  hidden : (labels F v z).card = 2 →
    0 < (serves G F v z).card + (usedSpare G F v z).card → ¬ F.Adj (v k) z
  avoid : ∀ l, k ≠ l → ∀ (f : V → Fin 5) (g : Fin 4 → Fin 5),
    ListMap G F v k l f g → f z ≠ g j
  bar : Barred G F v z j

theorem QuickSource.old (h : QuickSource G F v k z j)
    (act : (labels F v z).card = 2 →
      0 < (serves G F v z).card + (usedSpare G F v z).card) : ChainSource G F v k z j :=
  ⟨h.miss,h.diff,fun two => h.hidden two (act two),h.avoid⟩

theorem QuickHit.source (h : QuickHit G F v k x z j) (t : ChainTarget G F v k x)
    (r : FourFrame G F v) (crit : EdgeCritical G 5) (pair : Coupled G F)
    (all : ∀ a, Center F v a) (le : F ≤ G) : QuickSource G F v k z j := by
  obtain ⟨p,hp,quick,adj⟩ := h.boundary
  obtain ⟨f,off,same⟩ := h.witness
  have kj : k ≠ j := fun e => mem_labels.mp (hp.data t).2.1 (e ▸ (hp.data t).1)
  have mem : j ∈ labels F v z :=
    mem_labels.mpr (fun e => off.validAt ⟨fun a => kj (r.inj a.symm),fun a => t.out ⟨j,a⟩⟩ (le e) same.symm)
  refine ⟨mem,kj,?_,?_,quick.barred (hp.out t all) adj⟩
  · intro two pos seen
    obtain ⟨i,hi,diff⟩ : ∃ i ∈ labels F v z, i ≠ j := by
      by_contra! e
      have sub : labels F v z ⊆ {j} := fun i hi => mem_singleton.mpr (e i hi)
      have n := card_le_card sub
      rw [card_singleton] at n
      omega
    have step : ChainColor G F v k x z i :=
      .step hp adj seen (other_label mem hi diff.symm two) diff.symm
    exact h.outside ⟨i,step,r.binary_quick crit pair le all t step two pos⟩
  intro l kl c g M eq
  exact M.proper _ (hp.out t all) _ adj ((hp.color t all M kl).trans eq.symm)

end Erdos917
