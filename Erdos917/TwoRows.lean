import Erdos917.TwoTargets

/-!
# The part of the exterior rectangle still payable after the first bound

Write r for the allowed number of targets, t for the number reached
and m for the cover size. After r(r-m) has been paid, apply the
rectangle estimate to t rows and to the residual width p-r+m.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V} {A T : Finset V}
    {m i q : ℕ}

theorem ShoreData.remainder (h : ShoreData G F a A m i q) (le : F ≤ G)
    (large : 3 ≤ A.card) (T : Finset V) :
    (A.card - q - m) * (A.card - q - T.card) ≤
      holes F (A \ T) (absent F a \ A) + A.card := by
  rcases lt_or_ge m (A.card - q) with pos | zero
  · obtain ⟨R,rep,size⟩ := h.realized large pos
    obtain ⟨I,s,eq⟩ := h.exactCover large
    have pay := rep.remaining_payment le s.ind T
    rw [eq,size] at pay
    exact pay
  rw [Nat.sub_eq_zero_of_le zero,zero_mul]
  exact Nat.zero_le _

theorem ShoreData.two_rows (h : ShoreData G F a A m i q) (le : F ≤ G)
    (sub : T ⊆ A) (rep : 3 ≤ A.card → WitnessSet G F a A T) :
    T.card * T.card + T.card * ((absent F a \ A) \ ((absent F a \ A) ∩ contact G T)).card +
      (A.card - q - m)*(A.card - q - T.card) ≤
    holes F A (absent F a \ A) + m * T.card + 2*A.card := by
  let E := absent F a \ A
  let P := E ∩ contact G T
  have off : Disjoint T (A \ T) := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have eq := holes_disjoint F E off
  rw [union_sdiff_of_subset sub,holes_reverse F E A,holes_reverse F E T,
    holes_reverse F E (A \ T)] at eq
  change T.card*T.card+T.card*(E \ P).card+(A.card-q-m)*(A.card-q-T.card) ≤
    holes F A E + m*T.card + 2*A.card
  by_cases big : 3 ≤ A.card
  · have left := h.idle_target_rows le sub (rep big) big
    have right := h.remainder le big T
    unfold P E at *
    omega
  have idlePay : T.card * (E \ P).card ≤ holes F T E := by
    apply le_trans _ (holes_mono (F := F) le_rfl (Subset.refl T) (show E \ P ⊆ E from sdiff_subset))
    apply Eq.ge
    apply holes_full
    intro x hx p hp xp
    obtain ⟨mem,no⟩ := mem_sdiff.mp hp
    exact no (mem_inter.mpr ⟨mem,mem_contact.mpr ⟨x,hx,le xp.symm⟩⟩)
  have len := card_le_card sub
  have u := Nat.mul_le_mul (show T.card ≤ 2 by omega) (le_refl T.card)
  have v := Nat.mul_le_mul (show A.card - q - m ≤ 2 by omega)
    (show A.card-q-T.card ≤ A.card - T.card by omega)
  omega

theorem ShoreData.two_payment (s : ShoreData G F a (shore F a b c) m i q)
    (t : AnchorTriple F a b c) (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G) :
    let r := (shore F a b c).card - (q : ℝ)
    let f := reachLoss G F a b c q
    let g := serviceLoss G F a b c m
    r*(r-m) + (r-f)*(cost F 4 a - (shore F a b c).card - (r-m) - g) ≤
      holes F (shore F a b c) (exterior F a b c) + 2*((shore F a b c).card : ℝ) := by
  let A := shore F a b c
  let T := reached G F a b c
  have raw : (T.card : ℝ)*T.card + T.card*((idle G F a b c).card : ℝ) +
      (↑(A.card-q-m : ℕ) : ℝ)*↑(A.card-q-T.card : ℕ) ≤
      holes F A (exterior F a b c) + (m : ℝ)*T.card + 2*A.card := by
    exact_mod_cast s.two_rows le inter_subset_left (t.reached_set crit nar le)
  have fit : T.card + q ≤ A.card := s.targets T inter_subset_left (t.reached_set crit nar le)
  have size : q + m ≤ A.card := s.size
  rw [Nat.cast_sub (show m ≤ A.card-q by omega),Nat.cast_sub (show T.card ≤ A.card-q by omega),
    Nat.cast_sub (show q ≤ A.card by omega)] at raw
  dsimp only
  unfold reachLoss
  unfold A T at raw
  have pay := congrArg (fun w : ℝ => ((reached G F a b c).card : ℝ)*w)
    (serviceLoss_eq G F a b c m)
  linarith only [raw,pay]

end Erdos917
