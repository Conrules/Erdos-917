import Erdos917.DemandSum
import Erdos917.CliqueBound

/-!
# Degree requirements on a set containing no clique of order four
-/

namespace Erdos917.Demand
open Finset SimpleGraph Concentration
open scoped Classical

variable {V : Type*} {F : SimpleGraph V} {S W H : Finset V} {c : V → ℝ} {r t h d : ℝ}

theorem clique_price (a : Prices F c W r r) (hr : 0 ≤ r)
    (inside : S ⊆ W) (cl : Complete F S) :
    S.card ≤ 3 ∧ ∑ z ∈ S, (r-c z) ≤ r := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact ⟨by simp,by simpa using hr⟩
  have hxc := a.non x (inside hx)
  rcases (S.erase x).eq_empty_or_nonempty with e | ⟨y,hy⟩
  · have eq : S = {x} := by rw [← insert_erase hx,e,insert_empty_eq]
    rw [eq,sum_singleton]
    exact ⟨by simp,sub_le_self _ hxc⟩
  have yx := (mem_erase.mp hy).1
  have yS := (mem_erase.mp hy).2
  have xy := cl x hx y yS yx.symm
  have pr := a.edge x (inside hx) y (inside yS) xy
  rcases ((S.erase x).erase y).eq_empty_or_nonempty with e | ⟨z,hz⟩
  · have eq : S = {x,y} := by
      conv_lhs => rw [← insert_erase hx,← insert_erase hy,e,insert_empty_eq]
    rw [eq]
    have hxy : x ∉ ({y} : Finset V) := by simp [yx.symm]
    rw [card_insert_of_notMem hxy,card_singleton,sum_insert hxy,sum_singleton]
    exact ⟨by decide,by linarith only [pr]⟩
  have zy := (mem_erase.mp hz).1
  have hzx := (mem_erase.mp hz).2
  have zx := (mem_erase.mp hzx).1
  have zS := (mem_erase.mp hzx).2
  have xz := cl x hx z zS zx.symm
  have yz := cl y yS z zS zy.symm
  have e : (((S.erase x).erase y).erase z) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨tz,h1⟩ := mem_erase.mp ht
    obtain ⟨ty,h2⟩ := mem_erase.mp h1
    obtain ⟨tx,tS⟩ := mem_erase.mp h2
    exact a.forbid x (inside hx) y (inside yS) z (inside zS) t (inside tS) xy xz
      (cl x hx t tS tx.symm) yz (cl y yS t tS ty.symm) (cl z zS t tS tz.symm)
  have eq : S = {x,y,z} := by
    conv_lhs => rw [← insert_erase hx,← insert_erase hy,← insert_erase hz,e,insert_empty_eq]
  have tri := a.triple x (inside hx) y (inside yS) z (inside zS) xy xz yz
  rw [eq]
  have hxy : x ∉ ({y,z} : Finset V) := by simp [yx.symm,zx.symm]
  have hyz : y ∉ ({z} : Finset V) := by simp [zy.symm]
  rw [card_insert_of_notMem hxy,card_insert_of_notMem hyz,card_singleton,
    sum_insert hxy,sum_insert hyz,sum_singleton]
  exact ⟨by decide,by linarith only [tri]⟩

theorem triple_demand (a : Prices F c W r r) (hr : 0 ≤ r) (sub : H ⊆ W)
    (need : ∀ p ∈ H, t ≤ c p+((W.filter (F.Adj p)).card : ℝ))
    (size : h ≤ H.card) (slack : h+d ≤ t) :
    4*r*h ≤ 4*(∑ z ∈ W, c z)+3*(r-d)^2 := by
  obtain ⟨K,inc,cl,_,bill⟩ := priced_demand (r := r) sub
    (fun _ st complete => (clique_price a hr st complete).2) need size slack
  have n : (K.card : ℝ) ≤ 3 := by
    exact_mod_cast (clique_price a hr (inc.trans sub) cl).1
  exact bill.trans (by gcongr)

end Erdos917.Demand
