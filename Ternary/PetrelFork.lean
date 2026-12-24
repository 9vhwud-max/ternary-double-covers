import Ternary.PetrelUnits

/-! At five lines and 2d-4 pairs, recover the two centres and all tight rows. -/
namespace Ternary.Petrel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s r i j k : Fin d} {v w : Z}


/-- The two line directions are kept ordered: two on r, three on s. -/
structure Fork (L : List (Box d)) (r s : Fin d) : Prop where
  double : Double L
  a : C L 0=0
  b : C L 1=5
  c : C L 2+4=2*d
  rs : r≠s
  two : Xi L r=2
  three : Xi L s=3
  blank : ∀ i, i≠r → i≠s → Xi L i=0
  tight : ∀ i, sumI (tax L i)=2*quiet L i
  exact_edge : ∀ i j, Xij L i j=tax L i j+tax L j i

theorem fork (h : Double L) (a : C L 0=0) (b : C L 1=5) (c : C L 2+4=2*d) :
    ∃ r s, Fork L r s := by
  have p := sparse h (m:=2) (by decide) (by omega)
  obtain ⟨s,y⟩ := find_odd (Xi L) (by rw [sum_Xi,b])
  have nn := Xi_no_one h a s
  have q : ∃ r, r≠s ∧ 0<Xi L r := by
    apply Classical.byContradiction; intro z
    have t (i) : quiet L i+(if i=s then 1 else 0)=1 := by
      by_cases e : i=s
      · subst i; simp [quiet,show Xi L s≠0 by omega]
      have g : ¬0<Xi L i := fun g => z ⟨i,e,g⟩
      simp [quiet,show Xi L i=0 by omega,e]
    have u := congrArg sumI (funext t)
    rw [sumI_add,sumI_delta,sumOne] at u
    unfold blanks at p; omega
  obtain ⟨r,rs,pr⟩ := q
  have := Xi_no_one h a r
  have q := sum_two_le (Xi L) rs; rw [sum_Xi,b] at q
  have t : Xi L r=2 := by omega
  have u : Xi L s=3 := by omega
  have z (i) (ir : i≠r) (is' : i≠s) : Xi L i=0 := by
    have g := sum_three_le (Xi L) ir is' rs
    rw [sum_Xi,b] at g; omega
  have rowp (i) : 2*quiet L i ≤ sumI (tax L i) := by
    by_cases e : Xi L i=0
    · rw [quiet,ite_eq_left e]; have := tax_row h e; omega
    simp [quiet,e]
  have e : C L 2≤sumI (fun i => 2*quiet L i) := by
    have k (i) : quiet L i+(if i=r then 1 else 0)+(if i=s then 1 else 0)=1 := by
      by_cases ir : i=r
      · simp [ir,quiet,t,rs]
      by_cases is' : i=s
      · simp [is',quiet,u,rs.symm]
      simp [ir,is',quiet,z i ir is']
    have g := congrArg sumI (funext k)
    rw [sumI_add,sumI_add,sumI_delta,sumI_delta,sumOne] at g
    rw [sumI_mul]; omega
  obtain ⟨rows,edges⟩ := (fund L (fun i => 2*quiet L i) (tax L) rowp (tax_pair h)).2 e
  exact ⟨r,s,h,a,b,c,rs,t,u,z,rows,edges⟩

theorem Fork.zero (F : Fork L r s) : Xij L r s=0 := by
  rw [F.exact_edge]; simp [tax,F.two,F.three]

theorem Fork.source (F : Fork L r s) (hi : Xi L i=0) (v : Z) :
    sources L i v=0 := by
  have := sum3ge (sources L i) v
  rw [source_sum,F.a,hi] at this; omega

end Ternary.Petrel
