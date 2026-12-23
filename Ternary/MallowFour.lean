import Ternary.MallowSort

/-! Non-exactness costs at least one extra occurrence in every axis sum. -/
namespace Ternary.Mallow
open Lower Chart Joint Support Xylem Wren
open Active (Modular)
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096


def edge (a i j p k q l r : Nat) :=
  let b := j + 2*p + (k + 2*q) + (l + 2*r)
  decide ((a+2*i=0 → 9 ≤ b) ∧
    (a+2*i=0 → b=9 → (j+2*p)%3=0 ∧ (k+2*q)%3=0 ∧ (l+2*r)%3=0))

def pre (A B : P3) :=
  edge (c30 A) (c30 B) A.1.1.2 B.1.1.2 A.1.2.1 B.1.2.1 A.2.1.1 B.2.1.1

def cheap (x : P4) :=
  pre (l400 x) (l401 x) && pre (l410 x) (l411 x) &&
  pre (l420 x) (l421 x) && pre (l430 x) (l431 x)

def localTest (A B : P3) :=
  early (Xylem.mass A B) && screening (Xylem.mass A B) (add A B)

def passes (x : P4) :=
  localTest (l400 x) (l401 x) && localTest (l410 x) (l411 x) &&
  localTest (l420 x) (l421 x) && localTest (l430 x) (l431 x)

def widths (x : P4) :=
  13 ≤ wt (l401 x) ∧ 13 ≤ wt (l411 x) ∧ 13 ≤ wt (l421 x) ∧ 13 ≤ wt (l431 x)

variable {L : List (Box 4)}

theorem min_width (h : Modular L) (bad : ¬Double L) (i : Fin 4) :
    34 ≤ wt (Xylem.mass (part L i false) (part L i true)) := by
  rw [(axis_trio h i).size,wt_raw,wt_raw,wt_raw]
  have bound (v : Fin 3) := Active.Modular.sound cert3 (Active.Modular.restrict h i v)
  obtain ⟨v,hv⟩ := child_extra h bad i
  have extra : (restrictList L i v).length ≠ 11 :=
    fun n => hv (three_exact (Active.Modular.restrict h i v) n)
  have := bound 0; have := bound 1; have := bound 2
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega

theorem width_data (h : Modular L) (m : L.length = 21) (bad : ¬Double L) :
    widths (table L) := by
  have minB (i : Fin 4) : 13 ≤ wt (part L i true) := by
    have fc := min_width h bad i
    rw [Xylem.mass,wt_add,wt_add] at fc
    have sz : wt (part L i false) + wt (part L i true) = 21 := by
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
  exact ⟨minB 0,minB 1,minB 2,minB 3⟩

theorem checks (h : Modular L) (bad : ¬Double L) : passes (table L) = true := by
  have v (i : Fin 4) : localTest (part L i false) (part L i true) = true :=
    by
      rw [localTest,Bool.and_eq_true]
      exact ⟨(axis_trio h i).low,(axis_trio h i).screen (min_width h bad i)⟩
  simp only [passes,Bool.and_eq_true]
  exact ⟨⟨⟨v 0,v 1⟩,v 2⟩,v 3⟩

theorem fast {x : P4} (p : passes x = true) : cheap x = true := by
  have aux (A B : P3) (t : localTest A B = true) : pre A B = true := by
    simp only [localTest,Bool.and_eq_true,early,decide_eq_true_eq] at t
    simp only [pre,edge,decide_eq_true_eq,Nat.two_mul,Xylem.mass,c30,c31,add,shape] at t ⊢
    exact ⟨t.1.1,t.1.2.1⟩
  simp only [passes,Bool.and_eq_true] at p
  simp only [cheap,Bool.and_eq_true]
  exact ⟨⟨⟨aux _ _ p.1.1.1,aux _ _ p.1.1.2⟩,aux _ _ p.1.2⟩,aux _ _ p.2⟩

theorem ones (h : Modular L) : Xylem.units (table L) = true := by
  have aux (i : Fin 4) (e : Joint.freq L (Joint.zero 4) = 0) :
      Joint.freq L (Joint.insert i true (Joint.zero 3)) ≠ 1 := by
    rw [freq_zero] at e
    rw [freq_one]
    exact not_one h e i
  simp only [Xylem.units,Xylem.singles,decide_eq_true_eq]
  rintro ⟨e,u|u|u|u⟩
  · exact aux 0 e u
  · exact aux 1 e u
  · exact aux 2 e u
  · exact aux 3 e u

def band (a b c t z : Nat) : Prop :=
    a+b+c+t+z = 21 ∧ 162 < a+2*b+4*c+8*t+16*z ∧ (a+2*b)%4=2 ∧
    6 ≤ 3*a+2*b ∧ 12 ≤ 2*a+2*b+c ∧ 54 ≤ 3*a+4*b+4*c+3*t ∧
    52 ≤ b+2*c+3*t+4*z

theorem necessary (h : Modular L) (m : L.length = 21) (bad : ¬Double L) :
    band (c40 (table L)) (c41 (table L)) (c42 (table L)) (c43 (table L)) (c44 (table L)) := by
  have test (f : List Nat) : allWeight 4 (fun t => 50400*coeff f t) 0 ≤
      total L (fun b => Active.Modular.budget 4 (coeff f) (pairs b)) :=
    Active.Modular.layer (coeff f) h
  simp only [rank_table L (Active.Modular.budget 4 _)] at test
  have u : 50400 ≤ c40 (table L)*25200+c41 (table L)*16800+c42 (table L)*0+
      c43 (table L)*0+c44 (table L)*0 := test [0,0,0,0,1]
  have v : 604800 ≤ c40 (table L)*100800+c41 (table L)*100800+c42 (table L)*50400+
      c43 (table L)*0+c44 (table L)*0 := test [0,0,0,1]
  have w : 2721600 ≤ c40 (table L)*151200+c41 (table L)*201600+c42 (table L)*201600+
      c43 (table L)*151200+c44 (table L)*0 := test [0,0,1]
  have strict : 2*3^4 < total L (fun b => 2^pairs b) :=
    Nat.lt_of_le_of_ne (Active.Modular.volume h) fun eq => bad (at_min h eq.symm)
  have rem := residue h
  rw [rank_table L (fun k => 2^k)] at strict rem
  have aux (x : P4) (p : 13 ≤ wt (l401 x)) (q : 13 ≤ wt (l411 x))
      (r : 13 ≤ wt (l421 x)) (s : 13 ≤ wt (l431 x)) :
      52 ≤ c41 x+2*c42 x+3*c43 x+4*c44 x := by
    simp only [wt,c30,c31,c32,c33,l401,l411,l421,l431,c41,c42,c43,c44,P0] at *
    omega


  obtain ⟨p,q,r,s⟩ := width_data h m bad
  refine ⟨(mass_table L).trans m,?_,?_,?_,?_,?_,aux _ p q r s⟩
  all_goals simp only [Nat.reducePow,Nat.reduceMul,Nat.pow_zero,Nat.mul_one,P0] at * <;> omega

end Ternary.Mallow
