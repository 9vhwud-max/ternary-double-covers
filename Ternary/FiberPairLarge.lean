import Ternary.FiberPairSmall
import Ternary.FiberPairTwelve
import Ternary.FiberPairUnion

namespace Ternary.FiberPair
open Lower Chart
set_option maxHeartbeats 500000
variable {I : Ax} {L : Fam} {i j : Nat} {u v w : Fin 3}

theorem resid (L : Fam) (i j : Nat) (u v : Fin 3) :
    size (part L i u) j v + size (cut L i u) j v = size L j v := by
  have e : part (part L i u) j v = part (part L j v) i u := by
    simp only [part,List.filter_filter,Bool.and_comm]
  unfold size
  rw [part_cut,e]
  exact len_cut _ _ _

theorem twice (L : Fam) (i j : Nat) (hu : u ≠ v) (hv : u ≠ w) (hw : v ≠ w) (a : Fin 3) :
    size (cut L i u) j a + size (cut L i v) j a + size (cut L i w) j a = 2*size L j a := by
  have s := len3 (part L j a) i
  rw [sum_order hu hv hw] at s
  have := len_cut (part L j a) i u; have := len_cut (part L j a) i v
  have := len_cut (part L j a) i w
  simp only [size,part_cut] at *
  omega

theorem four7 (h : Valid I L) (hd : I.Nodup) (he : I.length = 4) (hn : L.length=7)
    (hi : i ∈ I) :
    (line I L i = 8 ∧ ∀ u, size L i u = 1 ∨ size L i u = 5) ∨
    (line I L i = 12 ∧ ∀ u, 2 ≤ size L i u) := by
  have hT := class4 h hd he
  have e : full I L = 44 := by unfold Good4 at hT; omega
  obtain ⟨a,b,c,p,q,s,r⟩ := getRow class3 h hd he hi
  rcases (fourCol r).2.1 hn e with ⟨et,ea,eb,ec⟩ | ⟨et,ea,eb,ec⟩
  · left; refine ⟨et,?_⟩
    intro z; rcases (show z=a ∨ z=b ∨ z=c by omega) with rfl|rfl|rfl <;> omega
  · right; refine ⟨et,?_⟩
    intro z; rcases (show z=a ∨ z=b ∨ z=c by omega) with rfl|rfl|rfl <;> omega

theorem four9 (h : Valid I L) (hd : I.Nodup) (he : I.length = 4) (hn : L.length=9)
    (hi : i ∈ I) (z : Fin 3) : size L i z = 3 := by
  have hT := class4 h hd he
  have e : full I L = 72 := by unfold Good4 at hT; omega
  obtain ⟨a,b,c,p,q,s,r⟩ := getRow class3 h hd he hi
  obtain ⟨ea,eb,ec⟩ := (fourCol r).2.2.2 hn e
  rcases (show z=a ∨ z=b ∨ z=c by omega) with rfl|rfl|rfl <;> omega

theorem four6 (h : Valid I L) (hd : I.Nodup) (he : I.length = 4) (hn : L.length=6)
    (hb : ∀ i ∈ I, ∀ u, size L i u ≤ 5) : full I L = 32 := by
  have hT := class4 h hd he
  obtain ⟨⟨j,hj,ej⟩,_⟩ := between (line I L) he (by decide)
  change 4 * line I L j ≤ full I L at ej
  obtain ⟨a,b,c,_,_,_,r⟩ := getRow class3 h hd he hj
  have := hb j hj c
  have := (fourCol r).1 hn
  unfold Good4 at hT; omega

theorem other (hd : I.Nodup) (he : I.length=5) (hi : i ∈ I) : ∃ j ∈ I, i ≠ j := by
  have el := List.length_erase_of_mem hi
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ (show I.erase i ≠ [] by
    intro h; rw [h,List.length_nil] at el; omega)
  by_cases p : i=j
  · subst j; exact False.elim (hd.not_mem_erase hj)
  exact ⟨j,List.mem_of_mem_erase hj,p⟩

theorem marginal (h : Valid I L) (hd : I.Nodup) (he : I.length = 5)
    (hi : i ∈ I) (a : Fin 3) : Good4 (cut L i a).length (full (I.erase i) (cut L i a)) :=
  class4 (h.slice hd hi a) (hd.erase i) (by rw [List.length_erase_of_mem hi,he])

theorem child (h : Valid I L) (hd : I.Nodup) (he : I.length = 5)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) (a : Fin 3) :
    let K := cut L i a
    let t := line (I.erase i) K j
    (K.length = 9 → ∀ z, size K j z = 3) ∧
    (K.length = 8 → t=14 ∧ (∀ z, 2 ≤ size K j z ∧ size K j z ≤ 3) ∧ ∃ z, size K j z = 3) ∧
    (K.length = 7 → (t=8 ∧ ∀ z, size K j z=1 ∨ size K j z=5) ∨ (t=12 ∧ ∀ z, 2 ≤ size K j z)) := by
  have hl : (I.erase i).length = 4 := by rw [List.length_erase_of_mem hi,he]
  have hm := (List.mem_erase_of_ne hne.symm).mpr hj
  have hs := h.slice hd hi a
  exact ⟨fun n => four9 hs (hd.erase _) hl n hm,
    fun n => four8 hs (hd.erase _) hl n hm,fun n => four7 hs (hd.erase _) hl n hm⟩

end Ternary.FiberPair
