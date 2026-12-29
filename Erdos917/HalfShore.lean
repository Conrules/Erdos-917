import Erdos917.HalfTangent

/-!
# Retained arcs on a shore with half or none of the quadratic allowance

The degree bound uses the original matching slack even when the
edge weights have a separate correction for missing pairs.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {m i q : ℕ} {t r v d z h u : ℝ} {e : V → ℝ}

theorem ShoreData.adjusted_arc_price (s : ShoreData G F a (shore F a b c) m i q)
    (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (pay : PairWeights G F (shore F a b c) e (pairPrice F a b c) d)
    (high : ∀ x ∈ shore F a b c, cost F 4 x-cost F 4 a ≤ e x)
    (choice : z = 1 ∧ u = 0 ∨ z = 1/2 ∧ u = (m : ℝ)^2/2)
    (hh : 1 ≤ h) (allow : pairPrice F a b c < 0 → 1+z ≤ h)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    let A := shore F a b c
    let P := cost F 4 a - A.card
    let w := pairPrice F a b c
    let L := extraCost F A (cost F 4 a)-m*w
    let H := (∑ x ∈ A, e x)-m*w
    0 ≤ 4*r*v*(u+t*(h*H)-shoreArcs F A) +
      (1+v)*(v*(r*m+2*m+P-t*(d-z*w))^2+(P^2+4*L)) := by
  intro A P w L H
  have hl : 0 ≤ L := s.remaining p crit pair le minimum
  have hp : 0 ≤ P := by unfold P A; linarith only [shore_margin F a b c]
  by_cases big : 3 ≤ A.card
  case neg =>
    have zero : shoreArcs F A = 0 := if_neg big
    have hu : 0 ≤ u := by rcases choice with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> positivity
    have pos := zero_le_one.trans hh
    have inc : 0 ≤ H := hl.trans (sub_le_sub (sum_le_sum high) le_rfl)
    rw [zero,sub_zero]
    positivity
  obtain ⟨I,hi,size⟩ := s.exactCover big
  obtain ⟨_,col⟩ := (shore_anchors p.ab p.ac p.bc).binary crit le pair.narrow
  obtain ⟨_,mat⟩ := hi.matching col
  obtain ⟨R,hR,bd,deg⟩ := mat.degree_remainder p crit pair le minimum s size big
  have fit : 2*((A \ I).card : ℝ) ≤ 2*(m : ℝ)+P+R := by
    unfold A
    rw [size]
    linarith only [hp,hR]
  have use := pay.shift_tangent (z := z) (u := u) mat le col deg fit
    (by rw [size]; exact choice) hh allow ht hr
  dsimp only at use
  rw [size] at use
  have price : 0 ≤ 4*r*(u+t*(h*H)-shoreArcs F A) +
      (r*m+2*m+P-t*(d-z*w)+R)^2 := by
    rw [show shoreArcs F A = internalArcs F A from if_pos big]
    unfold H P w A
    linarith only [use]
  change R^2 ≤ P^2+4*L at bd
  have sq := spread_square (X := r*m+2*m+P-t*(d-z*w)) bd hv
  linarith only [mul_nonneg hv price,sq]

theorem ShoreData.shifted_price (s : ShoreData G F a (shore F a b c) m i q)
    (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (choice : z = 1 ∧ u = 0 ∨ z = 1/2 ∧ u = (m : ℝ)^2/2)
    (hh : 1 ≤ h) (allow : pairPrice F a b c < 0 → 1+z ≤ h)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    let A := shore F a b c
    let P := cost F 4 a - A.card
    let w := pairPrice F a b c
    let L := extraCost F A (cost F 4 a)-m*w
    0 ≤ 4*r*v*(u+t*(h*L)-shoreArcs F A) +
      (1+v)*(v*(r*m+2*m+P-t*(pairGain F b c-z*w))^2+(P^2+4*L)) := by
  exact s.adjusted_arc_price p crit pair le minimum (p.pair_weights crit pair le minimum)
    (fun _ _ => le_rfl) choice hh allow ht hr hv

theorem ShoreData.shifted_local (s : ShoreData G F a (shore F a b c) m i q)
    (p : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (pair : Coupled G F) (le : F ≤ G)
    (minimum : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (choice : z = 1 ∧ u = 0 ∨ z = 1/2 ∧ u = (m : ℝ)^2/2)
    (hh : 1 ≤ h) (allow : pairPrice F a b c < 0 → 1+z ≤ h)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    let A := shore F a b c
    let P := cost F 4 a - A.card
    let w := pairPrice F a b c
    let L := extraCost F A (cost F 4 a)-m*w
    let M := (holes F A (singleView F a b c) : ℝ)
    0 ≤ 4*r*v*(u+t*(h*(L+2/7*M))-shoreArcs F A) +
      (1+v)*(v*(r*m+2*m+P-t*(localGain F a b c-z*w))^2+(P^2+4*L)) := by
  intro A P w L M
  have raw := s.adjusted_arc_price p crit pair le minimum (p.local_weights crit pair le minimum)
    (fun _ _ => le_add_of_nonneg_right (by positivity)) choice hh allow ht hr hv
  dsimp only at raw
  rw [local_total] at raw
  unfold L M P w A
  linarith only [raw]

end Erdos917
