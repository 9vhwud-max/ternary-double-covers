import Ternary.PetrelFork

/-! A blank with two pairs into the double centre has forced transverse columns. -/
namespace Ternary.Petrel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s r i j k : Fin d} {v w : Z}


theorem Fork.classes (F : Fork L r s) (hi : Xi L i=0) :
    Xij L i s=0 ∧
    (Xij L i r=0 ∨ (Xij L i r=2 ∧ ∀ v, Y L i r v=0 ∨ Y L i r v=3)) := by
  classical
  have x := F.two; have y := F.three
  have ir : i≠r := by intro e; subst i; omega
  have is' : i≠s := by intro e; subst i; omega
  have d := F.tight i
  rw [quiet,ite_eq_left hi] at d
  have f : tax L i r=Xij L i r := by simp [tax,hi,x]
  have g : tax L i s=Xij L i s := by simp [tax,hi,y]
  have b := sum_two_le (tax L i) F.rs
  by_cases q : Xij L i r + Xij L i s=0
  · exact ⟨by omega,.inl (by omega)⟩
  have u (v : Z) : 3≤Y L i r v+Y L i s v := by
    obtain ⟨k,_,p⟩ := Avocet.shout_at F.double (F.source hi v)
    by_cases kr : k=r
    · subst k; omega
    by_cases ks : k=s
    · subst k; omega
    have a : shout L i k := ⟨v,F.source hi v,p⟩
    have e : tax L i k=2 := by simp [tax,hi,F.blank k kr ks,a]
    have := sum_three_le (tax L i) kr ks F.rs
    omega
  have yr := Y_sum L i r ir; have ys := Y_sum L i s is'
  have h0 := u 0; have h1 := u 1; have h2 := u 2
  unfold sum3 at yr ys
  have w (v : Z) : Y L i r v=0 ∨ Y L i r v=3 := by
    have a := Y_ne_one F.double F.a i hi r v
    have e := Y_ne_one F.double F.a i hi s v
    have l : Y L i r v+Y L i s v=3 := by
      rcases Sora.three v with rfl|rfl|rfl <;> omega
    omega
  have := w 0; have := w 1; have := w 2
  exact ⟨by omega,.inr ⟨by omega,w⟩⟩

theorem points_flip (L : List (Box d)) (i j : Fin d) (v w : Z) :
    points L i j v w=points L j i w v := by
  unfold points; apply congrArg (total L); funext b
  rw [Nat.add_comm (wide b i),Nat.mul_comm (touch b i v)]

theorem Fork.constant_row (F : Fork L r s) (hi : Xi L i=0) (ir : i≠r)
    (v : Z) (p : Y L i r v=0 ∨ Y L i r v=3) (w : Z) :
    3*points L i r v w=2*Y L i r v := by
  have f (z : Z) : points L i r v z%2=0 ∧ points L i r v z≤Y L i r v := by
    have t := inner_cap L ir v z
    rw [F.source hi v] at t
    exact ⟨point_even F.double ir v z,by omega⟩
  obtain ⟨u,z,a,b,c⟩ := other w
  have t := points_sum L ir v
  rw [perm3 _ a b c,F.source hi v] at t
  have := f w; have := f u; have := f z
  omega

theorem Fork.reverse (F : Fork L r s) (hi : Xi L i=0) (w : Z) :
    Xij L i r=0 ∧ Y L r i w=0 ∨
    Xij L i r=2 ∧ sources L r w + 2*Y L r i w=4 := by
  have ir : i≠r := by intro e; subst i; have := F.two; omega
  rcases (F.classes hi).2 with n|⟨n,p⟩
  · have e := Y_cap L r i ir.symm w; rw [Xij_symm L r i] at e
    exact .inl ⟨n,by omega⟩
  have q := points_sum L ir.symm w
  have u := Y_sum L i r ir
  have k (v : Z) := F.constant_row hi ir v (p v) w
  simp only [sum3,points_flip L r i] at q
  rw [F.two,n,sum3] at u
  have := k 0; have := k 1; have := k 2
  exact .inr ⟨n,by omega⟩

end Ternary.Petrel
