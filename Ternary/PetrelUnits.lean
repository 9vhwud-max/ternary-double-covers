import Ternary.PetrelLedger

/-! An integral price for unit directions; equality forces a fixed-point-free pairing. -/
namespace Ternary.Petrel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s r i j k : Fin d} {v w : Z}


noncomputable def flag (L : List (Box d)) (i j : Fin d) : Nat := by
  classical
  exact if shout L i j then 1 else 0

noncomputable def debit (L : List (Box d)) (i j : Fin d) :=
  (2-Xi L i)*flag L i j

theorem affordable (h : Double L) (u : ∀ i, Xi L i≤1) (i j : Fin d) :
    debit L i j+debit L j i≤Xij L i j := by
  classical
  have p := u i; have q := u j
  have e : shout L i j → 3≤Xi L j+Xij L i j := fun c => (call_edge c).2
  have f : shout L j i → 3≤Xi L i+Xij L i j := by
    intro c; rw [Xij_symm]; exact (call_edge c).2
  have g : shout L i j → shout L j i → Xi L i=0 → Xi L j=0 → 4≤Xij L i j :=
    fun b c x y => shout_both h x y b c
  by_cases a : shout L i j
  · have := e a
    by_cases b : shout L j i
    · have := f b
      simp [debit,flag,a,b]
      by_cases x : Xi L i=0
      · by_cases y : Xi L j=0
        · have := g a b x y; omega
        omega
      omega
    simp [debit,flag,a,b]; omega
  by_cases b : shout L j i
  · have := f b; simp [debit,flag,a,b]; omega
  simp [debit,flag,a,b]

theorem units (h : Double L) (a : C L 0≤2) (u : ∀ i, Xi L i≤1) :
    2*d+d%2 ≤ C L 1+C L 2 := by
  classical
  let G i := 2-Xi L i
  have cp (i) : 1≤sumI (flag L i) := by
    obtain ⟨j,e⟩ := call_exists h a (u i)
    have := sumI_ge (flag L i) j
    simpa [flag,e] using this
  have id (i) : sumI (debit L i)=G i*sumI (flag L i) :=
    sumI_mul (G i) (flag L i)
  have rows (i) : G i≤sumI (debit L i) := by
    rw [id]; exact Nat.le_mul_of_pos_right (G i) (cp i)
  have eq : sumI G + C L 1 = 2*d := by
    have z (i) : G i+Xi L i = 2*1 := Nat.sub_add_cancel (Nat.le_trans (u i) (by decide))
    have t := congrArg sumI (funext z)
    rw [sumI_add,sum_Xi,sumI_mul,sumOne] at t
    exact t
  obtain ⟨le,str⟩ := fund L G (debit L) rows (affordable h u)
  by_cases z : C L 2≤sumI G
  · obtain ⟨tight,edge⟩ := str z
    have one (i) : sumI (flag L i)=1 := by
      have t := tight i; rw [id] at t
      have o : G i=1 ∨ G i=2 := by have := u i; unfold G; omega
      rcases o with y|y <;> rw [y] at t <;> omega
    have rev (i j) (s : shout L i j) : shout L j i := by
      by_cases t : shout L j i
      · exact t
      have p := edge i j
      simp [debit,flag,s,t] at p
      have q := (call_edge s).2
      have ui := u i; have uj := u j
      have k : ∀ l, shout L i l → l=j := by
        intro l b
        by_cases r : l=j
        · exact r
        have v := sum_two_le (flag L i) r
        rw [one] at v; simp [flag,b,s] at v
      have := lone_cost h a (by omega) (call_edge s).1 k
      omega
    have sym (i j) : flag L i j=flag L j i := by
      have q : shout L i j ↔ shout L j i := ⟨rev i j,rev j i⟩
      simp only [flag,q]
    have diag (i) : flag L i i=0 := by
      have p : ¬shout L i i := fun r => (call_edge r).1 rfl
      simp [flag,p]
    have e := Ibis.even_degree (flag L) sym diag
    simp only [one,sumOne] at e
    omega
  omega

end Ternary.Petrel
