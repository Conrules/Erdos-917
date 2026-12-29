import Erdos917.PoolBridge
import Erdos917.Holes
import Erdos917.WitnessCommon

/-!
# High degrees into a common pool imply a rank bound
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b x y w : V} {U W D : Finset V}

theorem pool_meet (sm : (lackIn F D x : ℝ)+lackIn F D y+lackIn F D w < D.card) :
    ∃ z ∈ D, F.Adj x z ∧ F.Adj y z ∧ F.Adj w z := by
  let K := (D.filter (F.Adj x)).filter (F.Adj y)
  have sub : K ⊆ D := (filter_subset _ _).trans (filter_subset _ _)
  have low : (D.card:ℝ)-(lackIn F D x+(lackIn F D y:ℝ)) ≤ K.card :=
    restricted_common F D x y
  have keep : lackIn F K w ≤ lackIn F D w := card_le_card (filter_subset_filter _ sub)
  have all' : (K.filter (F.Adj w)).card + lackIn F K w = K.card :=
    card_filter_add_card_filter_not (F.Adj w)
  have kn : lackIn F D w < K.card := Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [sm,low])
  have pos : 0 < (K.filter (F.Adj w)).card := by omega
  obtain ⟨z,hz⟩ := card_pos.mp pos
  simp only [K,mem_filter] at hz
  exact ⟨z,hz.1.1.1,hz.1.1.2,hz.1.2,hz.2⟩

theorem pool_of_degrees (ab : F.Adj a b) (le : F ≤ G)
    (left : ∀ x ∈ U, x ≠ a ∧ ¬F.Adj a x ∧ F.Adj b x)
    (right : ∀ y ∈ W, y ≠ b ∧ ¬F.Adj b y ∧ F.Adj a y)
    (both : ∀ z ∈ D, F.Adj a z ∧ F.Adj b z)
    {L R : ℝ} (first : ∀ x ∈ U, (lackIn F D x:ℝ) < L)
    (second : ∀ y ∈ W, (lackIn F D y:ℝ) < R)
    (order : R ≤ L) (fit : 2*L+R ≤ D.card) : Pooled G a b U W := by
  refine ⟨le ab,Set.disjoint_left.mpr (fun {x} hx hw =>
    (left x hx).2.1 (right x hw).2.2),?_,fun x hx => le (left x hx).2.2,
    fun x hx => le (right x hx).2.2,?_⟩
  · intro t ht
    rcases ht with rfl|rfl
    · exact ⟨fun h => (left _ h).1 rfl,fun h => (right _ h).2.2.ne rfl⟩
    exact ⟨fun h => (left _ h).2.2.ne rfl,fun h => (right _ h).1 rfl⟩
  intro v hv i hi j hj
  have few (x) (hx : x ∈ (U : Set V) ∪ W) : (lackIn F D x:ℝ) < L :=
    hx.elim (first x) (fun h => lt_of_lt_of_le (second x h) order)
  obtain ⟨z,hz,iz,jz,vz⟩ := pool_meet (F:=F) (D:=D) (x:=i) (y:=j) (w:=v)
    (by linarith only [few i hi,few j hj,second v hv,fit])
  obtain ⟨az,bz⟩ := both z hz
  exact ⟨z,fun h => h.elim (fun h => (left z h).2.1 az) (fun h => (right z h).2.1 bz),
    le az,le bz,le vz,le iz,le jz⟩

variable [Fintype V]

theorem Pooled.holes (h : Pooled G a b U W) (crit : EdgeCritical G 5) (le : F ≤ G)
    (hu : ∀ x ∈ U, ¬F.Adj a x) (hw : ∀ y ∈ W, ¬F.Adj b y)
    (iu : ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y)
    (iw : ∀ x ∈ W, ∀ y ∈ W, ¬G.Adj x y) :
    (2 * U.card - lack F a) * (2 * W.card - lack F b) ≤ Erdos917.holes F U W := by
  have bound := witness_product (h.certified crit)
  have coe (S : Finset V) : Fintype.card (↑S : Set V) = S.card := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (by ext; simp)
  rw [holes_across,coe U,coe W] at bound
  have p := blockers_outside le hu iu
  have q := blockers_outside le hw iw
  refine le_trans ?_ (bound.trans (holes_mono le (Subset.refl U) (Subset.refl W)))
  apply Nat.mul_le_mul <;> omega

end Erdos917
