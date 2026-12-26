import Erdos917.CoverMatch
import Erdos917.Forced
import Erdos917.Lack

/-!
# Prefer matches to active vertices

Among the injections saturating a minimum cover, maximize the
number of mates that see an edge of the opposite shore. Then each
unmatched active vertex must use a private neighbor outside its
own shore. This leaves enough unmatched inactive vertices for a
second count of missing pairs.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A B U : Finset V} {f : V → V}
    {a b c x p : V}

noncomputable def unused (A U : Finset V) (f : V → V) :=
  U \ (A \ U).image f

noncomputable def quiet (G : SimpleGraph V) (A B : Finset V) :=
  A.filter (fun x => ¬SeesEdge G B x)

noncomputable def freeQuiet (G : SimpleGraph V) (A B U : Finset V) (f : V → V) :=
  quiet G (unused A U f) B

theorem CoverMatch.change (h : CoverMatch G A U f)
    (hx : x ∈ unused A U f) (e : G.Adj p x) :
    CoverMatch G A U (fun z => if z = p then x else f z) := by
  obtain ⟨hu,no⟩ := mem_sdiff.mp hx
  refine ⟨h.stable,?_,?_,?_⟩
  · intro z hz
    split
    · exact hu
    · exact h.mate z hz
  · intro z hz
    split
    · subst z
      exact e
    · exact h.edge z hz
  · intro y hy z hz eq
    by_cases u : y = p <;> by_cases v : z = p <;> simp only [u,v,if_true,if_false] at eq
    · exact u.trans v.symm
    · exact (no (mem_image.mpr ⟨z,hz,eq.symm⟩)).elim
    · exact (no (mem_image.mpr ⟨y,hy,eq⟩)).elim
    · exact h.inj hy hz eq

/-- No exchange can replace an inactive mate with an unmatched active vertex. -/
structure Preferred (G : SimpleGraph V) (A B U : Finset V) (f : V → V) : Prop
    extends CoverMatch G A U f where
  optimal : ∀ x ∈ unused A U f, SeesEdge G B x →
    ∀ p ∈ A \ U, G.Adj p x → SeesEdge G B (f p)

variable [Fintype V]

theorem CoverMatch.preferred (h : CoverMatch G A U f) (B : Finset V) :
    ∃ m, Preferred G A B U m := by
  let D := univ.filter (CoverMatch G A U)
  let L (m : V → V) := (A \ U).filter fun z => SeesEdge G B (m z)
  have non : D.Nonempty := ⟨f,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨m,hm,best⟩ := D.exists_max_image (fun m => (L m).card) non
  have ok := (mem_filter.mp hm).2
  refine ⟨m,ok,?_⟩
  intro t ht seen r hr rt
  by_contra bad
  let n (z : V) := if z = r then t else m z
  have hn : n ∈ D := mem_filter.mpr ⟨mem_univ _,ok.change ht rt⟩
  have sub : insert r (L m) ⊆ L n := by
    intro z hz
    rcases mem_insert.mp hz with eq | mem
    · subst z
      exact mem_filter.mpr ⟨hr,by simpa [n] using seen⟩
    obtain ⟨zU,good⟩ := mem_filter.mp mem
    have ne : z ≠ r := fun eq => bad (eq ▸ good)
    exact mem_filter.mpr ⟨zU,by simpa [n,ne] using good⟩
  have le := (card_le_card sub).trans (best n hn)
  rw [card_insert_of_notMem (show r ∉ L m from fun mem => bad (mem_filter.mp mem).2)] at le
  exact Nat.not_succ_le_self _ le

omit [Fintype V] in
theorem Preferred.external (h : Preferred G A B U f) (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F)
    (hx : x ∈ unused A U f) (active : SeesEdge G B x) :
    ∃ p, p ∉ A ∧ ¬F.Adj a p ∧ G.Adj x p ∧
      ∀ y ∈ A, SeesEdge G B y → G.Adj y p → y = x := by
  have hu := (mem_sdiff.mp hx).1
  obtain ⟨t,miss,e,priv⟩ := an.private_active crit le nar (h.stable.sub hu)
  refine ⟨t,?_,miss,e,priv⟩
  intro ht
  have hp : t ∈ A \ U := mem_sdiff.mpr ⟨ht,fun mem => h.stable.ind x hu t mem e⟩
  have eq := priv (f t) (h.stable.sub (h.mate t hp)) (h.optimal x hx active t hp e.symm)
    (h.edge t hp).symm
  exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨t,hp,eq⟩)

theorem Preferred.free_bound (h : Preferred G A B U f) (an : Anchors F a b c A B)
    (crit : EdgeCritical G 5) (le : F ≤ G) (nar : Narrow G F) (no : ∀ z ∈ A, ¬F.Adj a z) :
    2 * U.card - lack F a ≤ (freeQuiet G A B U f).card := by
  let T := (unused A U f).filter (SeesEdge G B)
  have info (u : T) : u.val ∈ unused A U f ∧ SeesEdge G B u.val := mem_filter.mp u.property
  choose p hp using fun u : T => h.external an crit le nar (info u).1 (info u).2
  have inj : Function.Injective p := by
    intro u v eq
    apply Subtype.ext
    exact (hp v).2.2.2 _ (h.stable.sub (mem_sdiff.mp (info u).1).1) (info u).2
      (eq ▸ (hp u).2.2.1)
  let L := univ.filter fun y => ¬F.Adj a y
  have sub : univ.image p ⊆ L \ A := by
    intro y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(hp u).2.1⟩,(hp u).1⟩
  have inside : A ⊆ L := fun _ hy => mem_filter.mpr ⟨mem_univ _,no _ hy⟩
  have count := (Nat.add_le_add_right (card_le_card sub) _).trans_eq
    (card_sdiff_add_card_eq_card inside)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at count
  have part : T.card + (freeQuiet G A B U f).card = (unused A U f).card :=
    card_filter_add_card_filter_not _
  have mat : (A \ U).image f ⊆ U := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact h.mate t ht
  have split : (unused A U f).card + ((A \ U).image f).card = U.card :=
    card_sdiff_add_card_eq_card mat
  have coverSize := card_sdiff_add_card_eq_card h.stable.sub
  have cap : ((A \ U).image f).card ≤ (A \ U).card := card_image_le
  change 2 * U.card - L.card ≤ _
  omega

end Erdos917
