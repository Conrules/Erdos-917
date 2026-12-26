import Erdos917.Packing
import Mathlib.Data.Fintype.Powerset

/-!
# Uniformly trimming private incidences

Maximize the total size of a packing with one available matching
index per vertex. A private family of surviving incidences could
replace any one matching in the packing. Its size is therefore at
most the average size of the matchings. Privacy is always tested
against the original relation, including removed incidences.
-/

namespace Erdos917
open Finset
open scoped Classical

variable {V : Type*} {H : V → V → Prop} {T : Finset (V × V × V)}

/-- The residual incidences after removing the packed pairs. -/
def residual (H : V → V → Prop) (T : Finset (V × V × V)) (x y : V) : Prop :=
  H x y ∧ ∀ z, (x,y,z) ∉ T

/-- The pairs are required to survive in `D`, but the witness must
be private even in the original relation `H`. -/
def PrivateIn (H D : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∃ p, D x p ∧ ∀ y ∈ S, H y p → y = x

private theorem replace_index (pack : Packing H T) (S : Finset V)
    (priv : PrivateIn H (residual H T) S) (z : V) :
    ∃ U, Packing H U ∧ U.card = (T.filter fun e => ¬ e.2.2 = z).card + S.card := by
  choose w hw using fun x : S => priv x.val x.property
  let a (x : S) := (x.val,w x,z)
  let B := T.filter fun e => ¬ e.2.2 = z
  let C := univ.image a
  have old {x y d : V} (e : (x,y,d) ∈ B) : (x,y,d) ∈ T ∧ d ≠ z := mem_filter.mp e
  have fresh {x y d : V} (e : (x,y,d) ∈ C) :
      d = z ∧ x ∈ S ∧ residual H T x y ∧ ∀ u ∈ S, H u y → u = x := by
    obtain ⟨i,_,eq⟩ := mem_image.mp e
    change (i.val,w i,z) = (x,y,d) at eq
    obtain ⟨rfl,h⟩ := Prod.mk.inj eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨rfl,i.property,hw i⟩
  refine ⟨B ∪ C,⟨?_,?_,?_⟩,?_⟩
  · intro x y d e
    rcases mem_union.mp e with e | e
    · exact pack.present (old e).1
    · exact (fresh e).2.2.1.1
  · intro x y d d' e e'
    rcases mem_union.mp e with e | e <;> rcases mem_union.mp e' with e' | e'
    · exact pack.unique (old e).1 (old e').1
    · exact ((fresh e').2.2.1.2 _ (old e).1).elim
    · exact ((fresh e).2.2.1.2 _ (old e').1).elim
    · exact (fresh e).1.trans (fresh e').1.symm
  · intro x y u v d e e' h
    rcases mem_union.mp e with e | e <;> rcases mem_union.mp e' with e' | e'
    · exact pack.induced (old e).1 (old e').1 h
    · exact ((old e).2 (fresh e').1).elim
    · exact ((old e').2 (fresh e).1).elim
    · have eq := (fresh e').2.2.2 x (fresh e).2.1 h
      obtain ⟨i,_,hi⟩ := mem_image.mp e
      obtain ⟨j,_,hj⟩ := mem_image.mp e'
      have ij : i = j := Subtype.ext ((congrArg Prod.fst hi).trans
        (eq.trans (congrArg Prod.fst hj).symm))
      subst j
      have pairs := hi.symm.trans hj
      exact ⟨eq,congrArg (fun b => b.2.1) pairs⟩
  · have dis : Disjoint B C := by
      apply disjoint_left.mpr
      rintro ⟨x,y,d⟩ hb hc
      exact (old hb).2 (fresh hc).1
    have inj : Function.Injective a := fun _ _ he => Subtype.ext (congrArg Prod.fst he)
    rw [card_union_of_disjoint dis]
    unfold C B
    rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe]

theorem private_average [Fintype V] (pack : Packing H T) (best : ∀ U, Packing H U → U.card ≤ T.card)
    {S : Finset V} (priv : PrivateIn H (residual H T) S) :
    Fintype.card V * S.card ≤ T.card := by
  have each (z : V) : S.card ≤ (T.filter fun e => e.2.2 = z).card := by
    obtain ⟨U,hu,he⟩ := replace_index pack S priv z
    have lt := best U hu
    have eq := card_filter_add_card_filter_not (s := T) (fun e => e.2.2 = z)
    omega
  calc
    _ = ∑ _z : V, S.card := by simp
    _ ≤ ∑ z : V, (T.filter fun e => e.2.2 = z).card := sum_le_sum fun z _ => each z
    _ = _ := by
      simp only [card_filter]
      rw [sum_comm]
      simp

/-- Finite uniform trimming. The cardinality of `B` is both an upper bound for
the number of removed pairs and a bound for `|V| * |S|` for every
private set of surviving incidences. -/
theorem trimPrivate {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V → ∀ H : V → V → Prop,
      ∃ B : Finset (V × V), (B.card : ℝ) < ε * Fintype.card V ^ 2 ∧
        ∀ S : Finset V, PrivateIn H (fun x y => H x y ∧ (x,y) ∉ B) S →
          Fintype.card V * S.card ≤ B.card := by
  obtain ⟨N,hn⟩ := packingBound he
  refine ⟨N,?_⟩
  intro V _ large H
  let pool := univ.filter (Packing H)
  have empty : Packing H ∅ := by constructor <;> simp
  have nonempty : pool.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,empty⟩⟩
  obtain ⟨T,ht,opt⟩ := exists_max_image pool Finset.card nonempty
  have hp := (mem_filter.mp ht).2
  let B := T.image fun e => (e.1,e.2.1)
  have eq : B.card = T.card := hp.count
  refine ⟨B,by rw [eq]; exact hn large hp,?_⟩
  intro S priv
  rw [eq]
  apply private_average hp (fun U hu => opt U (mem_filter.mpr ⟨mem_univ _,hu⟩))
  intro x hx
  obtain ⟨y,⟨adj,miss⟩,only⟩ := priv x hx
  exact ⟨y,⟨adj,fun z hz => miss (mem_image.mpr ⟨(x,y,z),hz,rfl⟩)⟩,only⟩

end Erdos917
