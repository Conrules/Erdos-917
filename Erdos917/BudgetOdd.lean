import Erdos917.BudgetCommon
import Erdos917.BudgetObstruction

/-!
# Forcing a color with nonbipartite common neighborhoods
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {K L R X Y C : Finset V} {n k t : ℕ}
    {z : V} {w : V → Fin 5} {O : Set V}

/-- The set witnessing nonbipartiteness can depend on both x and z. -/
structure JointOdd (G : SimpleGraph V) (a y : V) (C : Finset V) : Prop where
  ay : G.Adj a y
  out : a ∉ C
  miss : ∀ x ∈ C, ¬G.Adj a x
  hit : ∀ x ∈ C, G.Adj x y
  link : ∀ x ∈ C, ∀ z ∈ C, z ≠ x →
    ¬TwoOn G {u | G.Adj a u ∧ G.Adj x u ∧ G.Adj z u ∧ u ≠ y}

theorem JointOdd.of_set (ay : G.Adj a y) (out : a ∉ C) (miss : ∀ x ∈ C, ¬G.Adj a x)
    (hit : ∀ x ∈ C, G.Adj x y) (odd : ¬TwoOn G O)
    (base : ∀ u ∈ O, G.Adj a u ∧ u ≠ y)
    (all : ∀ x ∈ C, ∀ u ∈ O, G.Adj x u) : JointOdd G a y C := by
  refine ⟨ay,out,miss,hit,?_⟩
  rintro x hx z hz _ ⟨w,L,small,inside,ok⟩
  have sub (u) (hu : u ∈ O) :=
    And.intro (base u hu).1 (And.intro (all x hx u hu)
      (And.intro (all z hz u hu) (base u hu).2))
  exact odd ⟨w,L,small,fun u m => inside _ (sub u m),
    fun u m v n => ok _ (sub u m) _ (sub v n)⟩

theorem JointOdd.away (h : JointOdd G a y C) (hx : x ∈ C) : a ≠ x ∧ a ≠ y :=
  ⟨fun e => h.out (e.symm ▸ hx), h.ay.ne⟩

theorem JointOdd.forced (hnot : ¬G.Colorable 5) (h : JointOdd G a y C) (hx : x ∈ C) (hz : z ∈ C)
    (ne : z ≠ x) (col : ProperOff G x y w) : w z = w a := by
  by_contra za
  have side : z ≠ x ∧ z ≠ y := ⟨ne,(h.hit z hz).ne⟩
  have ay := col.validAt (h.away hx) h.ay
  have zy := col.validAt side (h.hit _ hz)
  let T : Finset (Fin 5) := {w a,w y,w z}
  have small : (univ \ T).card ≤ 2 := by
    have eq : T.card = 3 := card_triple_eq_three_iff.mpr ⟨ay,Ne.symm za,zy.symm⟩
    rw [card_sdiff_of_subset (subset_univ _),eq,card_univ,Fintype.card_fin]
  apply h.link x hx z hz ne
  refine ⟨w,univ \ T,small,?_,?_⟩
  · rintro u ⟨au,xu,zu,uy⟩
    have ua := (col.validAt (h.away hx) au).symm
    have ux := col.validAt ⟨xu.ne.symm,uy⟩ xu.symm
    have uz := (col.validAt side zu).symm
    have wy : w u ≠ w y := by rw [← col.conflict hnot]; exact ux
    simp [T,ua,wy,uz]
  · rintro u ⟨_,xu,_,uy⟩ v _ e
    exact col.validAt ⟨xu.ne.symm,uy⟩ e

end Erdos917.Budget
