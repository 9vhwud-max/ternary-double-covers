import Ternary.ActiveRefine

/-! Arithmetic for the contact transfer between productive lines. -/
namespace Ternary.Active.Refine
open Lower Chart

/-- One positive position provides the claimed credit simultaneously
for all relevant linear lower bounds on the tariff. -/
private theorem credits {t x n s : Nat} (hw : x=60/t ∧ 1≤t ∧ t≤5)
    (hn : 2 ≤ n) (hs : s = if t ≤ 1 then 1 else 0) :
    let X := (3+s)*x
    let Y := 3*(n*x)
    X+36 ≤ Y ∧ X+150 ≤ Y+30*t ∧ X+81 ≤ Y+9*t ∧ X+105 ≤ Y+15*t ∧
    (t=1 → X+120 ≤ Y) ∧ (2 ≤ t → X=3*x) := by
  have h := Nat.mul_le_mul_right x hn
  rcases price hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    subst s <;> simp <;> omega

private theorem cold_cost {t x r X Y H : Nat}
    (hw : x=60/t ∧ 1≤t ∧ t≤5)
    (cap : r ≤ 10+t) (few : t=1 → r≤7) (contacts : H+3 ≤ r)
    (first : X+450 ≤ Y+30*r) (second : X+243 ≤ Y+9*r) :
    3*x + X + 5*H ≤ Y := by
  have := price hw
  omega

theorem contested (N W T S : Cut → Nat) (a b c v : Cut)
    (e : ∀ g : Cut → Nat, g a + (g b + g c + g v) = sum4 g)
    (p : T b ≤ T c) (q : T c ≤ T v)
    (hw : ∀ u, W u=60/T u ∧ 1≤T u ∧ T u≤5)
    (hs : ∀ u, S u = if 0 < N u ∧ T u ≤ 1 then 1 else 0)
    (za : N a = 0) (ta : T a = 1) (nb : 2 ≤ N b) (nc : 2 ≤ N c) (nv : 2 ≤ N v)
    (cap : T b + T c + T v ≤ 11)
    (gap : sum4 (fun u => 3*(N u*W u)) < sum4 (fun u => (3+S u)*W u)) :
    triangle N T := by
  let X (u) := (3+S u)*W u
  let Y (u) := 3*(N u*W u)
  have s (u) (hu : 2 ≤ N u) : S u = if T u ≤ 1 then 1 else 0 := by
    rw [hs]; simp [show 0<N u by omega]
  have db := credits (hw b) nb (s b nb)
  have dc := credits (hw c) nc (s c nc)
  have dv := credits (hw v) nv (s v nv)
  have wa : W a=60 := by rw [(hw a).1,ta]
  have xa : X a=180 := by simp [X,hs,za,wa]
  have ya : Y a=0 := by simp [Y,za]
  have gx := e X
  have gy := e Y
  change sum4 Y < sum4 X at gap
  rw [xa] at gx
  rw [ya] at gy
  have g : Y b + Y c + Y v < 180 + (X b + X c + X v) := by omega
  unfold X Y at g
  have tb : 2 ≤ T b := by have := hw b; omega
  rw [db.2.2.2.2.2 tb,dc.2.2.2.2.2 (by omega),dv.2.2.2.2.2 (by omega)] at g
  have mb := Nat.mul_le_mul_right (W b) nb
  have mc := Nat.mul_le_mul_right (W c) nc
  have mv := Nat.mul_le_mul_right (W v) nv
  obtain ⟨pat,_,pay⟩ := harsh (hw b) (hw c) (hw v) p q cap (by omega)
  have eq (x : Cut) (hx : 2 ≤ N x) (big : N x*W x ≤ 2*W x+10) : N x = 2 := by
    have := min_pay (hw x)
    by_cases h : 3 ≤ N x
    · have := Nat.mul_le_mul_right (W x) h; omega
    omega
  exact ⟨a,b,c,v,unique e,za,eq b nb (by omega),
    eq c nc (by omega),eq v nv (by omega),ta,pat⟩

private theorem position_credits (N W T S : Cut → Nat) (u : Cut)
    (hw : W u=60/T u ∧ 1≤T u ∧ T u≤5)
    (hs : S u = if 0<N u ∧ T u ≤ 1 then 1 else 0) (hn : 2 ≤ N u) :
    let X := (3+S u)*W u
    let Y := 3*(N u*W u)
    X+150 ≤ Y+30*T u ∧ X+81 ≤ Y+9*T u ∧ X+105 ≤ Y+15*T u := by
  have r := credits hw hn (show S u = if T u ≤ 1 then 1 else 0 by
    rw [hs]; simp [show 0<N u by omega])
  exact ⟨r.2.1,r.2.2.1,r.2.2.2.1⟩

theorem bridge_numeric (N W T S H F : Cut → Nat) (a : Cut) (ex : Nat)
    (hw : ∀ u, W u=60/T u ∧ 1≤T u ∧ T u≤5)
    (hs : ∀ u, S u = if 0 < N u ∧ T u ≤ 1 then 1 else 0)
    (hn : ∀ u, 2*N u ≤ sum4 N ∧ N u%2=0)
    (hm : sum4 N%4=2) (za : N a=0) (cap : sum4 T ≤ 10+2*T a)
    (caseSplit : (ex=0 ∧ (T a=1 → sum4 T ≤ 8) ∧ H a=0 ∧ ∀ u, H u+1 ≤ T u) ∨
      (ex=1 ∧ T a=1 ∧ ∀ u, H u ≤ T u))
    (hf : ex=1 → T a=1 → triangle N T → 11 ≤ sum4 T → sum4 T ≤ 12 →
      sum4 H ≤ sum4 T → 31 ≤ 2*sum4 T+sum4 H → 7 ≤ sum4 H → F a = 1) :
    sum4 (fun u => (3+S u)*W u) + 5*sum4 H ≤
      sum4 (fun u => 3*(N u*W u)) + 5*(ex*sum4 T) + 30*sum4 F := by
  obtain ⟨b,c,v,p,q,e⟩ := arrange T a
  have en := e N
  rw [za] at en
  have hb := hn b
  have hc := hn c
  have hv := hn v
  have nb : 2 ≤ N b := by omega
  have nc : 2 ≤ N c := by omega
  have nv : 2 ≤ N v := by omega
  have db := position_credits N W T S b (hw b) (hs b) nb
  have dc := position_credits N W T S c (hw c) (hs c) nc
  have dv := position_credits N W T S v (hw v) (hs v) nv
  let X (u) := (3+S u)*W u
  let Y (u) := 3*(N u*W u)
  have xa : X a=3*W a := by simp [X,hs,za]
  have ya : Y a=0 := by simp [Y,za]
  change sum4 X + 5*sum4 H ≤ sum4 Y + 5*(ex*sum4 T) + 30*sum4 F
  have gx := e X
  have gy := e Y
  rw [xa] at gx
  rw [ya] at gy
  have t := e T
  have k := e H
  simp only [X,Y] at gx gy ⊢
  rcases caseSplit with ⟨rfl,few,z,contacts⟩|⟨he,ta,contacts⟩
  · have m := contacts b
    have n := contacts c
    have o := contacts v
    have h := cold_cost (x:=W a) (r:=T b+T c+T v)
      (X:=X b+X c+X v) (Y:=Y b+Y c+Y v) (H:=sum4 H) (hw a)
      (by omega) (by omega) (by omega) (by unfold X Y; omega) (by unfold X Y; omega)
    unfold X Y at h
    omega
  have hH : sum4 H ≤ sum4 T := by
    have := contacts a
    have := contacts b
    have := contacts c
    have := contacts v
    omega
  have wa : W a=60 := by rw [(hw a).1,ta]
  rw [he,Nat.one_mul]
  by_cases bad : sum4 Y+5*sum4 T < sum4 X + 5*sum4 H
  · unfold X Y at bad
    have tr := contested N W T S a b c v e p q hw hs za ta nb nc nv (by omega) (by omega)
    have f := hf he ta tr (by omega) (by omega) hH (by omega) (by omega)
    have := e F
    omega
  unfold X Y at bad
  omega

end Ternary.Active.Refine
