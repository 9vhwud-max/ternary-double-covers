import Ternary.HeronClub

/-! A busy panel contains two full Boolean grids of marks. -/
namespace Ternary.Heron
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover

/-- Each marked occurrence has two choices on every axis. -/
def Doubles (f : Weight d) := ∀ i v, 2*f v ≤ inflate i f v

private theorem side_sum (s : Side) :
    (if overlap none s=1 then 1 else 0)+
      sum3 (fun z => if overlap (some z) s=1 then 1 else 0) = 2 := by
  cases s with
  | one x => revert x; decide
  | omitOne x => revert x; decide

theorem mark_double (b : Box d) : Doubles (mark b) := by
  intro i v
  by_cases h : vol v b=1
  · obtain ⟨t,ht,hv⟩ := factor v b i
    rw [vol_compatible h i,Nat.one_mul,h] at ht
    subst t
    simp only [inflate,mark,h,ite_true,child,hv,Nat.mul_one,side_sum]
    exact Nat.le_refl _
  · simp [mark,h]

theorem count_double (L : List (Box d)) : Doubles (countAt L) := by
  intro i v
  have he := total_le L _ _ (fun b _ => mark_double b i v)
  simp only [inflate,sum3,total_plus,total_scale,count_marks] at he
  exact he

theorem inflate_across (i j : Fin d) (f : Weight d) :
    inflate i (inflate j f) = inflate j (inflate i f) := by
  by_cases e : i=j
  · subst j; rfl
  funext v
  simp only [inflate,sum3,child,put_comm _ i j _ _ e]
  omega

theorem Doubles.keep {f : Weight d} (h : Doubles f) (i : Fin d) :
    Doubles (inflate i f) := by
  intro j v
  rw [inflate_across j i]
  have ha := h j (put v i none)
  have hb := h j (child v i 0)
  have hc := h j (child v i 1)
  have he := h j (child v i 2)
  change 2*(f (put v i none)+(f (child v i 0)+f (child v i 1)+f (child v i 2))) ≤
    inflate j f (put v i none)+(inflate j f (child v i 0)+inflate j f (child v i 1)+
      inflate j f (child v i 2))
  omega

theorem copied {f : Weight d} {v : Window d} (h : Doubles f) (hs : shares I c v) :
    2^I.length * f v ≤ sweep I f c := by
  induction I generalizing v f with
  | nil => simp [sweep,hs.fixed]
  | cons i l ih =>
    have he : shares l c (put v i (axis c i)) := by
      intro j hj
      by_cases e : i=j
      · subst j
        exact axis_put_self _ _ _
      rw [axis_put_other _ _ _ _ e]
      exact hs j (by simp [hj,Ne.symm e])
    have hh := ih (h.keep i) he
    have hp : inflate i f (put v i (axis c i))=inflate i f v := by
      simp only [inflate,sum3,child,put_twice]
    rw [hp] at hh
    rw [sweep,List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (h i v)) hh

theorem busy_mass (h : Double L) (I : List (Fin d)) :
    2*census 1 1 (busy L I) ≤ 2^I.length * census 1 1 (countAt L) := by
  have hp (v : Window d) : 2^I.length * (2*busy L I v) ≤ sweep I (countAt L) v := by
    unfold busy
    split
    · next hw =>
      obtain ⟨w,hs,hz⟩ := hw
      have ht : 2 ≤ countAt L w := by
        have := even_units h w
        have := List.length_pos_iff.mpr hz
        unfold countAt; omega
      exact Nat.le_trans (Nat.mul_le_mul_left _ ht) (copied (count_double L) hs)
    · simp
  have hh := census_mono 1 1 hp
  rw [census_mul,census_mul,uniform_sweep,
    show 4^I.length = 2^I.length*2^I.length from Nat.mul_pow 2 2 _,Nat.mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_left hh (Nat.pow_pos (by decide))

end Ternary.Heron
