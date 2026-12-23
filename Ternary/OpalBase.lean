import Ternary.Nova

/-! A seventeen-occurrence base for the geometric saving. -/
namespace Ternary.OpalBase
open Lower Chart DawnMix HaloAxis KiteFace KiteCore
set_option maxHeartbeats 5600000
set_option maxRecDepth 4000

def cardRate (n : Nat) := if n ≤ 14 then MintDual.basic n else
    if n=15 then 282 else if n=16 then 306 else 329

theorem initial (n : Nat) (s : n ≤ 17) :
    9*cardRate n+6*NovaSlope.save 17 n ≤ 176*n :=
  (show ∀ v : Fin 18, 9*cardRate v.val+6*NovaSlope.save 17 v.val ≤ 176*v.val
    by decide +kernel) ⟨n,by omega⟩

private def test (n x y z : Nat) : Bool :=
  if z < n ∧ n+3 ≤ x+y+z ∧ x+y+z ≤ 2*n then
    let f := 2*n-(x+y+z)
    let b := min ((n-f)/3) (min (x/2) (n-z))
    decide (cardRate f+(cardRate x+cardRate y+cardRate z)+16*b+1 ≤ 2*cardRate n)
  else true

private theorem cert : ∀ i : Fin 3, ∀ z : Fin 17, ∀ y : Fin (z.val+1),
    ∀ x : Fin (y.val+1), test (i.val+15) x.val y.val z.val = true := by decide +kernel

private theorem sorted (n x y z f b : Nat) (size : 15 ≤ n ∧ n ≤ 17)
    (p : x ≤ y ∧ y ≤ z ∧ z < n ∧ x+y+z+f=2*n ∧ f+3 ≤ n)
    (u : 3*b+f ≤ n) (l : 2*b ≤ x ∧ z+b ≤ n) :
    cardRate f+(cardRate x+cardRate y+cardRate z)+16*b+1 ≤ 2*cardRate n := by
  have t := cert ⟨n-15,by omega⟩ ⟨z,by omega⟩ ⟨y,Nat.lt_succ_of_le p.2.1⟩ ⟨x,Nat.lt_succ_of_le p.1⟩
  change test (n-15+15) x y z=true at t
  rw [Nat.sub_add_cancel size.1] at t
  unfold test at t
  rw [ite_eq_left (by omega),show 2*n-(x+y+z)=f by omega] at t
  simp only [decide_eq_true_eq] at t
  omega

theorem table (n x y z f b : Nat) (size : 15 ≤ n ∧ n ≤ 17)
    (h : x+y+z+f=2*n) (w : f+3 ≤ n) (u : 3*b+f ≤ n)
    (hx : 2*b ≤ x ∧ x+b ≤ n ∧ x<n) (hy : 2*b ≤ y ∧ y+b ≤ n ∧ y<n)
    (hz : 2*b ≤ z ∧ z+b ≤ n ∧ z<n) :
    cardRate f+(cardRate x+cardRate y+cardRate z)+16*b+1 ≤ 2*cardRate n := by
  rcases (show (x≤y ∧ y≤z) ∨ (x≤z ∧ z≤y) ∨ (y≤x ∧ x≤z) ∨
    (y≤z ∧ z≤x) ∨ (z≤x ∧ x≤y) ∨ (z≤y ∧ y≤x) by omega) with r|r|r|r|r|r
  · exact sorted n x y z f b size (by omega) u (by omega)
  · have := sorted n x z y f b size (by omega) u (by omega);omega
  · have := sorted n y x z f b size (by omega) u (by omega);omega
  · have := sorted n y z x f b size (by omega) u (by omega);omega
  · have := sorted n z x y f b size (by omega) u (by omega);omega
  have := sorted n z y x f b size (by omega) u (by omega);omega

private theorem profile (n f : Nat) (r q m : Fin 3 → Nat)
    (p : ∀ j, 0 < r j) (e : ∀ j, r j + m j + f = n + q j)
    (t : sum3 r + f = n) (l : sum3 q = f) :
    sum3 m + f = 2*n ∧ f+3 ≤ n ∧
    ∃ i, 3*r i + f ≤ n ∧ ∀ j, 2*r i ≤ m j ∧ m j+r i ≤ n ∧ m j<n := by
  have := p 0;have := p 1;have := p 2
  have := e 0;have := e 1;have := e 2
  unfold sum3 at *
  have a : ∃ i, r i ≤ r 0 ∧ r i ≤ r 1 ∧ r i ≤ r 2 := by
    by_cases u : r 0 ≤ r 1 ∧ r 0 ≤ r 2
    · exact ⟨0,by omega⟩
    rcases Nat.le_total (r 1) (r 2) with v|v
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  obtain ⟨i,a⟩ := a
  refine ⟨by omega,by omega,i,by omega,fun j => ?_⟩
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> omega

private theorem add (T n f b W F S : Nat) (m X : Fin 3 → Nat)
    (size : 15 ≤ n ∧ n ≤ 17) (p : sum3 m+f=2*n) (q : f+3 ≤ n) (u : 3*b+f ≤ n)
    (v : ∀ j, 2*b ≤ m j ∧ m j+b ≤ n ∧ m j<n)
    (e : W=F+sum3 X) (a : F ≤ S+T*b)
    (r : 16*S ≤ T*cardRate f) (l : ∀ j, 16*X j ≤ T*cardRate (m j)) :
    16*W ≤ T*2*cardRate n := by
  have t := Nat.mul_le_mul_left T (table n _ _ _ _ _ size p q u (v 0) (v 1) (v 2))
  simp only [Nat.mul_add,Nat.mul_left_comm T 16,←Nat.mul_assoc T 2] at t
  have := l 0;have := l 1;have := l 2
  unfold sum3 at e;omega

theorem rate {D : Nat} {A : List (Box D)} (h : ∀ t, tally A t % 2 = 0)
    (s : A.length ≤ 17) : 16*NovaCover.weight A ≤ 2^D*cardRate A.length := by
  induction D with
  | zero =>
    have := NovaCover.checker h (fun i => Fin.elim0 i)
    have u : 8*A.length ≤ cardRate A.length :=
      (show ∀ j : Fin 18, 8*j.val ≤ cardRate j.val by decide) ⟨A.length,by omega⟩
    omega
  | succ d ih =>
    by_cases l : A.length ≤ 14
    · rw [cardRate,ite_eq_left l];exact Nova.rate _ h l
    by_cases no : ∀ i, ∃ v, ∀ b ∈ A, axis b i ≠ .omitOne v
    · have x := NovaCover.checker h no
      have g : 8*A.length ≤ cardRate A.length :=
        (show ∀ j : Fin 18, 8*j.val ≤ cardRate j.val by decide) ⟨A.length,by omega⟩
      have := Nat.mul_le_mul_left (2^(d+1)) g
      rw [Nat.mul_left_comm (2^(d+1)) 8] at this;omega
    obtain ⟨i,tr⟩ : ∃ i, ∀ v, ∃ b ∈ A, axis b i=.omitOne v := by
      apply Classical.byContradiction;intro z
      refine no (fun i => ?_)
      apply Classical.byContradiction;intro u
      exact z ⟨i,fun v => Classical.byContradiction fun k => u ⟨v,fun b m e => k ⟨b,m,e⟩⟩⟩
    obtain ⟨p,e,t,g⟩ := LimeProfile.general i tr
    obtain ⟨w,y,j,u,v⟩ := profile A.length (total A (flag i)) (fun v => (hue A i v).length)
      (amount A i) (fun v => (restrictList A i v).length) p e t g
    rw [Nat.pow_succ]
    refine add _ _ _ _ _ _ _ _ (fun v => NovaCover.weight (restrictList A i v))
      (by omega) w y u v (NovaCover.split A i) (NovaCover.charge h i j) ?_ ?_
    · have a := ih (LimeFree.evenSingles h i) (by rw [LimeProfile.singles];omega)
      rw [LimeProfile.singles] at a;exact a
    exact fun v' => ih (LimeProfile.fixed h i v') (Nat.le_trans (Nat.le_of_lt (v v').2.2) s)

theorem start {D : Nat} {A : List (Box D)} (h : ∀ t, tally A t % 2 = 0)
    (s : A.length ≤ 17) :
    72*NovaCover.weight A + 2^D*(3*NovaSlope.save 17 A.length) ≤ 2^D*(88*A.length) := by
  have t := rate h s
  have u := Nat.mul_le_mul_left (2^D) (initial A.length s)
  rw [Nat.mul_add,Nat.mul_left_comm (2^D) 9,Nat.mul_left_comm (2^D) 6,Nat.mul_left_comm (2^D) 176] at u
  rw [Nat.mul_left_comm (2^D) 3,Nat.mul_left_comm (2^D) 88]
  omega

end Ternary.OpalBase
