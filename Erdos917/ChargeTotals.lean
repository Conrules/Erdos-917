import Erdos917.ChargeMap

/-!
# Exposure, adjacent pairs and triangles across two parts
-/

namespace Erdos917.Charge
open Finset SimpleGraph
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V] {F : Network V I} {d : Rates} {i : I}
    {X Y U : Finset V} {x y z : V} {w g : V → ℝ} {a q τ : ℝ}

def Network.expose (F : Network V I) (X : Finset V) (g : V → ℝ) (y : V) : ℝ :=
  ∑ x ∈ F.near X y, g x

def Network.hits (F : Network V I) (X Y : Finset V) (g w : V → ℝ) : ℝ :=
  ∑ y ∈ Y, w y*F.expose X g y

def Network.pairs (F : Network V I) (X : Finset V) (g : V → ℝ) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ F.near X x, g x*g y

def Network.triples (F : Network V I) (X Y : Finset V) (g w r : V → ℝ) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ F.near Y x, (g x*r y)*w y*(∑ z ∈ F.near Y x ∩ F.near Y y, w z)

omit [Fintype V]

theorem flip_edges (F : Network V I) (X Y : Finset V) (f : V → V → ℝ) :
    ∑ y ∈ Y, ∑ x ∈ F.near X y, f x y = ∑ x ∈ X, ∑ y ∈ F.near Y x, f x y := by
  simp only [Network.near,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [show F.graph.Adj y x ↔ F.graph.Adj x y from ⟨Adj.symm,Adj.symm⟩]

theorem flip_hits (F : Network V I) (X Y : Finset V) (g w : V → ℝ) :
    F.hits X Y g w = F.hits Y X w g := by
  unfold Network.hits Network.expose
  simp only [mul_sum]
  rw [flip_edges F X Y (fun x y => w y*g x)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem pairs_eq (F : Network V I) (X : Finset V) (g : V → ℝ) :
    F.pairs X g = F.hits X X g g := by
  simp only [Network.pairs,Network.hits,Network.expose,mul_sum]

theorem pairs_nonneg (F : Network V I) (X : Finset V) (non : ∀ v, 0 ≤ g v) :
    0 ≤ F.pairs X g :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (non x) (non y)

theorem expose_nonneg (F : Network V I) (X : Finset V) (non : ∀ v, 0 ≤ g v) (y : V) :
    0 ≤ F.expose X g y := sum_nonneg fun x _ => non x

theorem common_flip (F : Network V I) (X Y : Finset V) (w g : V → ℝ) (y : V) :
    ∑ z ∈ F.near Y y, w z*(∑ x ∈ F.near X y ∩ F.near X z, g x) =
      ∑ x ∈ F.near X y, g x*(∑ z ∈ F.near Y x ∩ F.near Y y, w z) := by
  have eq (z) : F.near X y ∩ F.near X z = F.near (F.near X y) z := by
    ext v; simp only [mem_inter,near_mem]; tauto
  have eq' (x) : F.near Y x ∩ F.near Y y = F.near (F.near Y y) x := by
    ext v; simp only [mem_inter,near_mem]; tauto
  simp_rw [eq,eq']
  exact flip_hits F (F.near X y) (F.near Y y) g w

theorem triples_eq (F : Network V I) (X Y : Finset V) (g w r : V → ℝ) :
    F.triples X Y g w r =
      ∑ y ∈ Y, ∑ z ∈ F.near Y y, r y * w y * w z * (∑ x ∈ F.near X y ∩ F.near X z, g x) := by
  have eq (y : V) :
      ∑ z ∈ F.near Y y, r y * w y * w z * (∑ x ∈ F.near X y ∩ F.near X z, g x) =
        ∑ x ∈ F.near X y, g x * r y * w y * (∑ z ∈ F.near Y x ∩ F.near Y y, w z) := by
    have h := congrArg ((r y * w y) * ·) (common_flip F X Y w g y)
    simp only [mul_sum] at h
    simp only [mul_sum]
    convert h using 1 <;>
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp_rw [eq]
  exact (flip_edges F X Y
    (fun x y => g x * r y * w y * (∑ z ∈ F.near Y x ∩ F.near Y y, w z))).symm

end

end Erdos917.Charge
