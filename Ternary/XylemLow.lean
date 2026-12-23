import Ternary.XylemBill

/-! The four copies of the transverse low-rank test before expanding
the rank-three entries. -/
namespace Ternary.Xylem
open Lower Chart Support Wren
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

def form (a i j k l p q r s t u v w x y z : Nat) : P4 :=
  ((((a,i),(j,p)),((k,q),(s,y))),(((l,r),(t,x)),((u,w),(v,z))))

def singles (a i j k l : Nat) :=
  decide (¬(a = 0 ∧ (i = 1 ∨ j = 1 ∨ k = 1 ∨ l = 1)))

def units (X : P4) := singles X.1.1.1.1 X.1.1.1.2 X.1.1.2.1 X.1.2.1.1 X.2.1.1.1

variable {L : List (Box 4)}

private theorem ok_at (h : Double L) (i j k l : Fin 4)
    (f : ∀ t : Fin 4 → Nat, sumI t = t i + (t j + (t k + t l)))
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) :
    admissible (Joint.C L 0) (Joint.Xi L i) (Joint.Xi L j) (Joint.Xij L i j)
      (Joint.Xi L k) (Joint.Xij L i k) (Joint.Xi L l) (Joint.Xij L i l) = true := by
  have pos := row_price h i
  rw [f] at pos
  simp only [tariff,ij,ik,il,ite_false,ite_true,Nat.zero_add] at pos
  simp only [admissible,pillar,spare,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨?_,pos⟩
  rintro ⟨p,q,⟨r,s⟩|⟨r,s⟩|⟨r,s⟩⟩
  · exact no_lone_pair h p ij q r s
  · exact no_lone_pair h p ik q r s
  · exact no_lone_pair h p il q r s

private theorem two (L : List (Box 4)) :
    Joint.Xij L 0 1 = (table L).1.1.2.2 ∧
    Joint.Xij L 0 2 = (table L).1.2.1.2 ∧
    Joint.Xij L 0 3 = (table L).2.1.1.2 ∧
    Joint.Xij L 1 2 = (table L).1.2.2.1 ∧
    Joint.Xij L 1 3 = (table L).2.1.2.1 ∧
    Joint.Xij L 2 3 = (table L).2.2.1.1 := by
  simp only [Joint.Xij, table, Joint.freq, show (0 : Fin 4) ≠ 1 by decide,
    show (0 : Fin 4) ≠ 2 by decide,
    show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 2 by decide,
    show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 3 by decide, ite_false]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals apply congrArg (total L); funext x; obtain ⟨a,b,c,d,_⟩ := x
  all_goals cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem scored_ok (h : Double L) : scored (table L) = true := by
  obtain ⟨pq,pr,ps,qr,qs,rs⟩ := two L
  have f (t : Fin 4 → Nat) : sumI t = t 0 + (t 1 + (t 2 + t 3)) := by
    rw [← Nat.add_zero (t 3)]
    rfl
  have h0 := ok_at h 0 1 2 3
    (by intro t; exact f t) (by decide) (by decide) (by decide)
  have h1 := ok_at h 1 0 2 3
    (by intro t; rw [f]; ac_rfl) (by decide) (by decide) (by decide)
  have h2 := ok_at h 2 0 1 3
    (by intro t; rw [f]; ac_rfl) (by decide) (by decide) (by decide)
  have h3 := ok_at h 3 0 1 2
    (by intro t; rw [f]; ac_rfl) (by decide) (by decide) (by decide)
  simp only [Joint.Xij_symm L 1 0, Joint.Xij_symm L 2 0, Joint.Xij_symm L 3 0, Joint.Xij_symm L 2 1, Joint.Xij_symm L 3 1, Joint.Xij_symm L 3 2,
    pq,pr,ps,qr,qs,rs] at h0 h1 h2 h3
  have r0 : Joint.C L 0 = (table L).1.1.1.1 := (Joint.freq_zero L).symm
  have t0 : Joint.Xi L 0 = (table L).1.1.1.2 := (Joint.freq_one L 0).symm
  have t1 : Joint.Xi L 1 = (table L).1.1.2.1 := (Joint.freq_one L 1).symm
  have t2 : Joint.Xi L 2 = (table L).1.2.1.1 := (Joint.freq_one L 2).symm
  have t3 : Joint.Xi L 3 = (table L).2.1.1.1 := (Joint.freq_one L 3).symm
  simp only [r0,t0,t1,t2,t3] at h0 h1 h2 h3
  simp only [scored,Bool.and_eq_true]
  exact ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩

theorem units_ok (h : Double L) : units (table L) = true := by
  simp only [units,singles,decide_eq_true_eq]
  rintro ⟨e,u|u|u|u⟩
  · exact Joint.no_one h 0 e u
  · exact Joint.no_one h 1 e u
  · exact Joint.no_one h 2 e u
  · exact Joint.no_one h 3 e u

def validRank (a b c d e : Nat) : Prop :=
  a+b+c+d+e = 22 ∧ a+2*b+4*c+8*d+16*e = 162 ∧
  12 ≤ 2*a+2*b+c ∧ 6 ≤ 3*a+2*b ∧ 44 ≤ b+2*c+3*d+4*e

theorem rank_ok (h : Double L) (m : L.length = 22) :
    validRank (c40 (table L)) (c41 (table L)) (c42 (table L))
      (c43 (table L)) (c44 (table L)) := by
  have test (f g : List Nat) := layer_sum h f g
  simp only [rank_table L (costs 4 0 _ _)] at test
  have a : 1440 ≤ c40 (table L)*240+c41 (table L)*240+c42 (table L)*120+
      c43 (table L)*0+c44 (table L)*0 := test [0,0,0,2] [0,0,5]
  have b : 60 ≤ c40 (table L)*30+c41 (table L)*20+c42 (table L)*0+
      c43 (table L)*0+c44 (table L)*0 := test [0,0,0,0,1] []
  refine ⟨(mass_table L).trans m,volume_table h,?_,?_,?_⟩
  · simp only [P0] at a ⊢; omega
  · simp only [P0] at b ⊢; omega
  have minB (i : Fin 4) : 11 ≤ wt (part L i true) := by
    have row := axis_row h i
    have fc := row.size
    have := row.p.floor
    have := row.q.floor
    have := row.r.floor
    rw [mass,wt_add,wt_add] at fc
    have sz : wt (part L i false) + wt (part L i true) = 22 := by
      rw [← m,← mass_table]
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
      · change wt (l400 (table L)) + wt (l401 (table L)) = mass4 (table L)
        simp only [l400,l401,wt,c30,c31,c32,c33,mass4,c40,c41,c42,c43,c44]
        ac_rfl
      · change wt (l410 (table L)) + wt (l411 (table L)) = mass4 (table L)
        simp only [l410,l411,wt,c30,c31,c32,c33,mass4,c40,c41,c42,c43,c44]
        ac_rfl
      · change wt (l420 (table L)) + wt (l421 (table L)) = mass4 (table L)
        simp only [l420,l421,wt,c30,c31,c32,c33,mass4,c40,c41,c42,c43,c44]
        ac_rfl
      · change wt (l430 (table L)) + wt (l431 (table L)) = mass4 (table L)
        simp only [l430,l431,wt,c30,c31,c32,c33,mass4,c40,c41,c42,c43,c44]
        ac_rfl
    omega
  have aux (x : P4) (p : 11 ≤ wt (l401 x)) (q : 11 ≤ wt (l411 x))
      (r : 11 ≤ wt (l421 x)) (s : 11 ≤ wt (l431 x)) :
      44 ≤ c41 x+2*c42 x+3*c43 x+4*c44 x := by
    simp only [wt,c30,c31,c32,c33,l401,l411,l421,l431,c41,c42,c43,c44,P0] at *
    omega
  exact aux _ (minB 0) (minB 1) (minB 2) (minB 3)

end Ternary.Xylem
