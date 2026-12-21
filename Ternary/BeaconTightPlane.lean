import Ternary.AuroraTightFinal
namespace Ternary.Active.Refine.Foot.Offset.BeaconT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k l : Fin d}
set_option maxHeartbeats 1000000


noncomputable def line (L : List (Box d)) (K : Window d → Nat) (j : Fin d) (x : Window d) :=
  K x * vote L x j

theorem const (s : Island L K a i) (j : Fin d) (x : Window d) (v) :
    line L K j (put x j v) = line L K j x := by
  by_cases e : serves L j x
  · simp [line,s.closed x j e,vote,e,keep e]
  have off : ¬serves L j (put x j v) := fun p => e (by
    simpa only [put_twice,put_back] using keep p (axis x j))
  simp [line,vote,e,off]

theorem countLine (h : Double L) (s : Island L K a i) (j : Fin d) :
    census 1 1 (line L K j) = 4*lines L K j := by
  have r := returns h s j j
  have diag (x) : holeAt L K j x * Contact.hits L j j x = 4 * holeAt L K j x := by
    by_cases t : serves L j x
    · rw [show Contact.hits L j j x=4 by simp [Contact.hits,allAt,sum4,sum3,vote,keep t]]
      omega
    simp [holeAt,vote,t]
  have r0 (x) : K x * vote L x j * vote L x j = line L K j x := by
    simp only [line,vote];split <;> simp
  rw [subtotal,funext diag,census_mul,funext r0] at r
  exact r.symm

noncomputable def qty (L : List (Box d)) (K : Window d → Nat) (j k : Fin d) (x : Window d) :=
    if axis x j=none ∧ axis x k=none then allAt k (line L K j) x else 0

theorem planes (h : Double L) (s : Island L K a i) (ne : k ≠ j) :
    census 1 1 (qty L K j k) = lines L K j ∧
    census 1 1 (fun x => qty L K j k x * qty L K k j x) = meet L K j k := by
  let F (x) := line L K j x * line L K k x
  have f (x) : F x=K x * vote L x j * vote L x k := by
    unfold F line
    rcases (show K x=0 ∨ K x=1 by have := s.binary x;omega) with e|e <;>simp [e]
  have ct : census 1 1 F = meet L K j k := by rw [funext f,←returns h s];rfl
  have r (g : Window d → Nat) :
      census 1 1 (fun x => if axis x j=none ∧ axis x k=none then allAt j (allAt k g) x else 0) =
        census 1 1 g := by
    rw [←pin g k,←pin (fun x => if axis x k=none then allAt k g x else 0) j]
    congr 1;funext x
    simp only [allAt,sum4,sum3,axis_put_other _ _ _ _ (Ne.symm ne)]
    by_cases p : axis x k=none <;>simp [p]
  have eq (x v) : allAt k (line L K j) (put x j v) = allAt k (line L K j) x := by
    simp only [allAt,sum4,sum3,put_comm _ _ _ _ _ (Ne.symm ne),const s]
  constructor
  · have c := r (line L K j)
    have e (x) : (if axis x j=none ∧ axis x k=none then allAt j (allAt k (line L K j)) x else 0) =
        4*qty L K j k x := by
      rw [allAt]
      simp only [sum4,sum3,eq,qty];split <;>omega
    rw [funext e,census_mul,countLine h s j] at c;omega
  have e (x) : allAt k F x = allAt k (line L K j) x * line L K k x := by
    simp only [F,allAt,sum4,sum3,const s,Nat.add_mul]
  rw [←ct,←r F]
  congr 1;funext x
  unfold qty
  simp only [and_comm (a:=axis x k = none) (b:=axis x j=none)]
  split
  · simp only [funext e]; simp only [allAt,sum4,sum3,Nat.mul_add,put_comm _ _ _ _ _ (Ne.symm ne),const s]
  simp

theorem planegap (h : Double L) (s : Island L K a i) (m : subtotal K (multiple L) = 0)
    (ne : k ≠ j) {r : Nat} (nj : lines L K j = 2*r) (nk : lines L K k = 2*r) :
    meet L K j k + 1 ≠ 4*r := by
  have lim (j k : Fin d) (ne : k≠j) (x) (v : qty L K j k x ≠ 0) : qty L K k j x ≤ 2 := by
    unfold qty at v ⊢
    split <;>try omega
    have n : allAt k (line L K j) x ≠ 0 := by split at v <;>omega
    obtain ⟨u,q⟩ := any_nonzero _ _ _ n
    have t : K (put x k u) ≠ 0 := fun e => q (by simp [line,e])
    have g : serves L j (put x k u) := Classical.byContradiction fun e => q (by simp [line,vote,e])
    obtain ⟨b,z⟩ := g.2
    have r := voice _ (keep g b) z k
    rw [show vote L (put (put x k u) j b) k=0 from ite_eq_right
      (fun p => ne (High.only s m (by rw [s.closed _ _ g];exact t) z p (keep g b)))] at r
    have : rival L j (put (put x k u) j b) k ≤ 1 := by unfold rival;split <;>decide
    have lo (v) : line L K k (put x j v) ≤ vote L (put (put x k u) j v) k := by
      rw [put_comm _ _ _ _ _ ne]
      by_cases p : serves L k (put x j v)
      · simp [line,vote,p,keep p,s.binary]
      simp [line,vote,p]
    have y := Nat.add_le_add (lo none) (Nat.add_le_add (Nat.add_le_add (lo (some 0)) (lo (some 1))) (lo (some 2)))
    simp only [allAt,sum4,sum3,put_twice] at y r ⊢
    omega
  let X := qty L K j k
  let Y := qty L K k j
  let W x := if X x=2 ∧ Y x=2 then 1 else 0
  have both (x) : 4*W x ≤ X x * Y x ∧ 3*(X x * Y x) ≤ 4*W x + 2*X x + 2*Y x := by
    by_cases z : X x=0
    · simp [W,z]
    by_cases u : Y x=0
    · simp [W,u]
    have a : Y x≤2 := lim _ _ ne x z
    have b : X x≤2 := lim _ _ (Ne.symm ne) x u
    rcases (show X x=1 ∨ X x=2 by omega) with e|e <;>
      rcases (show Y x=1 ∨ Y x=2 by omega) with f|f <;>simp [W,e,f]
  have lo := census_mono 1 1 (fun x => (both x).1)
  have hi := census_mono 1 1 (fun x => (both x).2)
  obtain ⟨cx,r⟩ := planes h s ne
  have cy := (planes h s (Ne.symm ne)).1
  unfold X Y at lo hi
  rw [census_mul,r] at lo
  rw [census_mul,r,census_add,census_add,census_mul,census_mul,census_mul,cx,cy] at hi
  omega

end Ternary.Active.Refine.Foot.Offset.BeaconT
