import Ternary.BridgePrice

/-! The second contact transfer, in sixths of a unit. -/
namespace Ternary.Active.Refine
open Lower Chart

def award (t h g : Nat) := max (10*(t-h)) (15*t-(17*g+6))

private theorem tab : ∀ t h g : Fin 6,
    g.val ≤ h.val → h.val ≤ t.val →
    3*(t.val-1)*h.val + (7*(t.val-1)+award t.val h.val g.val)*g.val ≤
      10*(t.val-1)*t.val := by decide

theorem funded {t h g : Nat} (x : t ≤ 5) (y : h ≤ t) (z : g ≤ h) :
    3*(t-1)*h + (7*(t-1)+award t h g)*g ≤ 10*(t-1)*t :=
  tab ⟨t,by omega⟩ ⟨h,by omega⟩ ⟨g,by omega⟩ z y

private theorem debit {n x t s : Nat}
    (hw : x=60/t ∧ 1≤t ∧ t≤5) (hn : 2≤n) (hs : s=if 0<n ∧ t≤1 then 1 else 0) :
    let X := 6*x+144*s
    let Y := 6*(n*x)
    X+264 ≤ Y+48*t ∧ X+162 ≤ Y+18*t ∧ X+210 ≤ Y+30*t ∧ X+72 ≤ Y ∧
    (t=1 → X+216 ≤ Y) ∧ (2≤t → s=0) := by
  have h := Nat.mul_le_mul_right x hn
  have hn' : 0<n := by omega
  rcases price hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    subst s <;> simp [hn'] <;> omega

private theorem cold {t x r X Y : Nat}
    (hw : x=60/t ∧ 1≤t ∧ t≤5)
    (cap : r ≤ 10+t) (few : t=1 → r≤7)
    (first : X+792 ≤ Y+48*r) (second : X+486 ≤ Y+18*r) :
    6*x + X + 10*(r-3) ≤ Y := by
  have := price hw
  omega

private theorem bonus_bounds {t h g : Nat} :
    10*t ≤ award t h g + 10*h ∧ 15*t ≤ award t h g+17*g+6 := by
  unfold award; omega


private theorem local_test {r h g a t x X Y e b l : Nat}
    (hw : x=60/t ∧ 1≤t ∧ t≤5)
    (p : 3 ≤ r) (cap : r ≤ 10+t)
    (first : X+792 ≤ Y+48*r) (second : X+486 ≤ Y+18*r)
    (third : X+630 ≤ Y+30*r)
    (status : (e=0 ∧ b=0 ∧ (t=1 → r≤7)) ∨
      (e=1 ∧ t=1 ∧ g≤h ∧ h≤r ∧ (b=1 ∨ (b=0 ∧ l=1))))
    (award1 : 10*r ≤ a+10*h) (award2 : 15*r ≤ a+17*g+18)
    (gap : Y+3*(r-3)*e+(7*(r-3)+a)*b+116*l < 6*x+X+10*(r-3)) :
    t=1 ∧ b=1 ∧ 10≤r ∧ r≤11 ∧ h≤r ∧ 28≤2*r+h ∧ 4≤h ∧ 6≤g ∧ 17≤r+g ∧
    Y < 6*x+X ∧ 6*x+X+10*(r-3) ≤ Y+3*(r-3)*e+(7*(r-3)+a)*b+116*l+60 := by
  rcases status with ⟨rfl,rfl,few⟩|⟨rfl,rfl,m,n,z⟩
  · have := cold hw cap few first second
    omega
  have x60 : x=60 := by rw [hw.1]
  rcases z with rfl|⟨rfl,rfl⟩ <;> simp only [Nat.mul_one,Nat.mul_zero] at gap ⊢ <;>
    by_cases small : r≤10 <;> simp only [true_and] <;> omega

def rem (T N : Cut → Nat) (u : Cut) :=
  if N u = 0 then 0 else T u-1

def ads (T H G N : Cut → Nat) (u : Cut) :=
  if N u = 0 then 0 else award (T u) (H u) (G u)

theorem deep_numeric (N W T S H G F U : Cut → Nat) (a : Cut) (e b : Nat)
    (hw : ∀ u, W u=60/T u ∧ 1≤T u ∧ T u≤5)
    (hs : ∀ u, S u = if 0 < N u ∧ T u ≤ 1 then 1 else 0)
    (hn : ∀ u, 2*N u ≤ sum4 N ∧ N u%2=0)
    (hm : sum4 N%4=2) (za : N a=0) (cap : sum4 T ≤ 10+2*T a)
    (status : (e=0 ∧ b=0 ∧ (T a=1 → sum4 T ≤ 8)) ∨
      (e=1 ∧ T a=1 ∧ H a=1 ∧ (∀ u, G u ≤ H u) ∧ (∀ u, H u ≤ T u) ∧
        ((b=1 ∧ G a=1) ∨ (b=0 ∧ U a=1))))
    (cert : b=1 → T a=1 → triangle N T → 11 ≤ sum4 T → sum4 T ≤ 12 →
      sum4 H ≤ sum4 T → 31 ≤ 2*sum4 T+sum4 H → 7 ≤ sum4 H →
      7 ≤ sum4 G → 19 ≤ sum4 T+sum4 G → F a = 1) :
    sum4 (fun u => 6*W u+144*S u+10*rem T N u) ≤
    sum4 (fun u => 6*(N u*W u) + (3*rem T N u*e+(7*rem T N u+ads T H G N u)*b)) +
      116*sum4 U+60*sum4 F := by
  obtain ⟨j,k,v,p,q,r⟩ := arrange T a
  have en := r N
  rw [za] at en
  have hj := hn j
  have hk := hn k
  have hv := hn v
  have nj : 2 ≤ N j := by omega
  have nk : 2 ≤ N k := by omega
  have nv : 2 ≤ N v := by omega
  have dj := debit (hw j) nj (hs j)
  have dk := debit (hw k) nk (hs k)
  have dv := debit (hw v) nv (hs v)
  let X (u) := 6*W u+144*S u
  let Y (u) := 6*(N u*W u)
  let P := T j + T k + T v
  let M := H j + H k + H v
  let B := G j + G k + G v
  let A := award (T j) (H j) (G j) + award (T k) (H k) (G k) + award (T v) (H v) (G v)
  have sa : S a=0 := by simp [hs,za]
  have pj := (hw j).2.1
  have pk := (hw k).2.1
  have pv := (hw v).2.1
  have md : sum4 (rem T N) = P-3 := by
    rw [←r]
    simp only [rem,za,ite_true,ite_eq_right (by omega : N j ≠ 0),
      ite_eq_right (by omega : N k ≠ 0),ite_eq_right (by omega : N v ≠ 0)]
    unfold P; omega
  have ad : sum4 (ads T H G N) = A := by
    rw [←r]
    simp only [ads,za,ite_true,ite_eq_right (by omega : N j ≠ 0),
      ite_eq_right (by omega : N k ≠ 0),ite_eq_right (by omega : N v ≠ 0),Nat.zero_add,A]
  have rt : T a + P = sum4 T := r T
  have rh : H a + M = sum4 H := r H
  have rg : G a + B = sum4 G := r G
  have hh : (e=0 ∧ b=0 ∧ (T a=1 → P≤7)) ∨
      (e=1 ∧ T a=1 ∧ B≤M ∧ M≤P ∧ (b=1 ∨ (b=0 ∧ U a=1))) := by
    rcases status with ⟨z,f,small⟩|⟨h,t,_,g,s,u⟩
    · exact .inl ⟨z,f,fun t => by have := small t; omega⟩
    exact .inr ⟨h,t,Nat.add_le_add (Nat.add_le_add (g j) (g k)) (g v),
      Nat.add_le_add (Nat.add_le_add (s j) (s k)) (s v),u.imp_left And.left⟩
  have ht : 10*P ≤ A+10*M ∧ 15*P ≤ A+17*B+18 := by
    have := bonus_bounds (t:=T j) (h:=H j) (g:=G j)
    have := bonus_bounds (t:=T k) (h:=H k) (g:=G k)
    have := bonus_bounds (t:=T v) (h:=H v) (g:=G v)
    unfold P A M B; omega
  have ineq :
      6*W a+(X j+X k+X v)+10*(P-3) ≤ Y j+Y k+Y v +
        3*(P-3)*e+(7*(P-3)+A)*b+116*U a+60*F a := by
    by_cases bad : Y j+Y k+Y v+3*(P-3)*e+(7*(P-3)+A)*b+116*U a <
        6*W a+(X j+X k+X v)+10*(P-3)
    · obtain ⟨ta,one,lo,up,m,k1,k2,k3,k4,gap,pay⟩ := local_test (hw a)
        (by unfold P; omega) (by omega) (by unfold P X Y; omega)
        (by unfold P X Y; omega) (by unfold P X Y; omega) hh ht.1 ht.2 bad
      have tb : 2 ≤ T j := by
        unfold X Y at gap
        have wa : W a = 60 := by rw [(hw a).1,ta]
        omega
      have tri := contested N W T S a j k v r p q hw hs za ta nj nk nv up (by
        rw [←r,←r]
        unfold X Y at gap
        rw [dj.2.2.2.2.2 tb,dk.2.2.2.2.2 (by omega),dv.2.2.2.2.2 (by omega)] at gap
        simp only [sa,za,dj.2.2.2.2.2 tb,dk.2.2.2.2.2 (by omega),dv.2.2.2.2.2 (by omega),
          Nat.zero_mul,Nat.add_zero]; omega)
      have h0 : H a=1 ∧ G a=1 := by
        rcases status with ⟨_,z,_⟩|⟨_,_,t,_,_,u⟩
        · omega
        rcases u with ⟨_,g⟩|⟨z,_⟩ <;> omega
      have := cert one ta tri (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      omega
    omega
  have hx : sum4 X = 6*W a+(X j+X k+X v) := by rw [←r]; simp [X,sa]
  have hy : sum4 Y = Y j+Y k+Y v := by rw [←r]; simp [Y,za]
  have u := r U
  have f := r F
  rw [←hx,←hy,←md,←ad] at ineq
  simp only [sum4,sum3,X,Y,Nat.add_mul,Nat.mul_add] at ineq u f ⊢
  omega

end Ternary.Active.Refine
