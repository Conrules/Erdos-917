import Erdos917.ChargeMap
import Erdos917.ChargeUtility

/-!
# Maximizing a continuous potential over the residual vertices
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}

def Network.free (F : Network V I) (U : Finset V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ¬F.graph.Adj x y

def Network.room (F : Network V I) (U : Finset V) (x : V) : Prop :=
  ∀ y ∈ U, x ≠ y ∧ ¬F.graph.Adj x y

structure State (F : Network V I) (U : Finset V) (w : V → ℝ) : Prop where
  free : F.free U
  non : ∀ v, 0 ≤ w v
  small : ∀ v, w v ≤ 1
  room : ∀ v, 0 < w v → F.room U v

def Network.penalty (F : Network V I) (d : Rates) (w : V → ℝ) : ℝ :=
  ∑ x, ∑ y, F.unitCost d x y * (w x*w y)

def Network.score (F : Network V I) (d : Rates) (a : ℝ)
    (U : Finset V) (w : V → ℝ) : ℝ :=
  100*(U.card:ℝ)+(∑ x, utility a d.b (w x))-F.penalty d w

structure Best (F : Network V I) (d : Rates) (a : ℝ)
    (U : Finset V) (w : V → ℝ) : Prop extends State F U w where
  top : ∀ U' w', State F U' w' → F.score d a U' w' ≤ F.score d a U w

theorem fixed_max (ha : 0 < a) (d : Rates) (free : F.free U) :
    ∃ w, State F U w ∧ ∀ g, State F U g → F.score d a U g ≤ F.score d a U w := by
  let top (v : V) : ℝ := if F.room U v then 1 else 0
  let R : Set (V → ℝ) := Set.univ.pi (fun v => Set.Icc 0 (top v))
  have mem (g : V → ℝ) : g ∈ R ↔ State F U g := by
    constructor
    · intro h
      have up (x) : g x ≤ top x := (h x (Set.mem_univ x)).2
      refine ⟨free,fun x => (h x (Set.mem_univ x)).1,fun x => (up x).trans ?_,?_⟩
      · unfold top; split <;> norm_num
      intro x hx
      by_contra no
      simpa [top,no] using hx.trans_le (up x)
    intro h x _
    refine ⟨h.non x,?_⟩
    unfold top
    split
    · exact h.small x
    exact le_of_not_gt (fun e => by exact (by assumption : ¬ F.room U x) (h.room x e))
  have compact : IsCompact R := isCompact_univ_pi (fun _ => isCompact_Icc)
  have ne : R.Nonempty :=
    ⟨fun _ => 0,(mem _).mpr ⟨free,fun _ => le_rfl,fun _ => zero_le_one,
      fun _ e => False.elim (lt_irrefl _ e)⟩⟩
  have cont : ContinuousOn (F.score d a U) R := by
    unfold Network.score Network.penalty
    refine ContinuousOn.sub (continuousOn_const.add ?_) ?_
    · apply continuousOn_finsetSum
      intro x _
      exact utility_cont ha _ (continuous_apply x).continuousOn (fun f hf => ((mem f).mp hf).non x)
    apply Continuous.continuousOn
    apply continuous_finsetSum
    intro x _
    apply continuous_finsetSum
    intro y _
    exact continuous_const.mul ((continuous_apply x).mul (continuous_apply y))
  obtain ⟨w,mw,hw⟩ := compact.exists_isMaxOn ne cont
  exact ⟨w,(mem _).mp mw,fun g mg => hw ((mem g).mpr mg)⟩

theorem best_exists (F : Network V I) (d : Rates) (ha : 0 < a) :
    ∃ U w, Best F d a U w := by
  let T := {U : Finset V // F.free U}
  have ne : Nonempty T := ⟨∅,by simp [Network.free]⟩
  have ex (S : T) := fixed_max ha d S.property
  choose f law mx using ex
  obtain ⟨S,_,hs⟩ := exists_max_image (univ : Finset T)
    (fun S => F.score d a S.val (f S)) univ_nonempty
  refine ⟨S.val,f S,law S,?_⟩
  intro X g state
  exact (mx ⟨X,state.free⟩ g state).trans (hs ⟨X,state.free⟩ (mem_univ _))

end

end Erdos917.Charge
