import Ternary.HubTightPrice
namespace Ternary.Active.Refine.Foot.Offset.HubTight
open Chart Lower Corner Cascade Toll Toll.Contact RG Front
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

noncomputable def miss (L : List (Box d)) (x : Window d) :=
  if 10 ≤ spare L x then 1 else 0

noncomputable def lost (L : List (Box d)) (j : Fin d) (x : Window d) :=
  if count L x ≠ 0 ∧ serves L j x ∧ 10 ≤ spare L (put x j none) ∧ crowd L x ≠ 1 ∧ crowd L x ≠ 4
  then 1 else 0

theorem two {x y : Window d} (ne : x ≠ y) (g : Window d → Nat) :
    g x + g y ≤ census 1 1 g := by
  let P (v) := if v=x then g v else 0
  let Q (v) := if v=x then 0 else g v
  have b (v) : P v + Q v = g v := by unfold P Q; split <;> omega
  have e := congrArg (census 1 1) (funext b)
  rw [census_add] at e
  rw [←e]
  simpa [P,Q,Ne.symm ne] using Nat.add_le_add (point_lower P x) (point_lower Q y)

theorem pair (s : Island L K a i) (n : K x ≠ 0) (p : K y ≠ 0) (ne : x ≠ y)
    (f : Window d → Nat) : f x + f y ≤ subtotal K f := by
  simpa [show K x = 1 by have := s.binary x;omega,show K y = 1 by have := s.binary y;omega,
    subtotal] using two ne (fun v => K v * f v)

private theorem bill (w : Five L) (j : Fin d) (n : count L y ≠ 0) :
    90*single L y + lost L j y + sumI (fun k => give L (axisFee L j) 0 (extra L j) k y) ≤ 120 := by
  rw [issue _ _ _ n,Nat.zero_mul,Nat.zero_mul,Nat.add_zero]
  let b := if serves L j y ∧ 10 ≤ spare L (put y j none) then 1 else 0
  let t := crowd L y
  let bonus := if t=5 then 8 else 0
  let cut := if t=2 ∨ t=3 then b else 0
  have r (k) : axisFee L j k y t * vote L y k + cut * (if k=j then 1 else 0) ≤
      baseFee t * vote L y k + bonus * (if k=j then 1 else 0) := by
    by_cases e : k=j
    · subst k
      by_cases g : serves L j y
      · by_cases y0 : 10 ≤ spare L (put y j none)
        · simp [vote,g,axisFee,b,bonus,cut,baseFee,y0]; (repeat' split) <;> omega
        simp [vote,g,axisFee,b,bonus,cut,baseFee,y0]; (repeat' split) <;> omega
      simp [vote,g,cut,b]
    simp [axisFee,e]
  have a := sumI_mono r
  rw [sumI_add,sumI_mul,sumI_delta,sumI_add,sumI_mul,sumI_mul,sumI_delta] at a
  change _ + _ ≤ baseFee t * t + _ at a
  have cap : t ≤ 5 := Carrier.cap w y
  change _ + _ + sumI (fun k => axisFee L j k y t * vote L y k) ≤ _
  unfold lost single
  change 90*(if 0 < count L y ∧ t ≤ 1 then 1 else 0) +
     (if count L y ≠ 0 ∧ serves L j y ∧ 10 ≤ spare L (put y j none) ∧ t ≠ 1 ∧ t ≠ 4 then 1 else 0) + _ ≤ _
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 by omega) with f|f|f|f|f|f <;>
    by_cases g : serves L j y <;> by_cases v : 10 ≤ spare L (put y j none) <;>
    simp [cut,b,bonus,f,baseFee,g,v,n,show 0 < count L y by omega] at a ⊢ <;> omega

theorem estimate (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) (sm : subtotal K (spare L) < 20)
    (n : K x ≠ 0) (r : 10 ≤ spare L x) (u : serves L j x) :
    100*subtotal K (emptyAt L) + 90*subtotal K (single L) +
        subtotal K (spare L) + subtotal K (lost L j) ≤ 120*subtotal K (occupied L) + 20 := by
  have cap := census_mono 1 1 (fun y => Nat.mul_le_mul_left (K y)
    (show 10 * miss L y ≤ spare L y by unfold miss; split <;> omega))
  rw [show (fun y => K y * (10 * miss L y)) = (fun y => 10*(K y * miss L y)) by
    funext;ac_rfl,census_mul] at cap
  have b := pooled_on s.closed _ _ _ _ (fun _ _ g z => line h w j g z)
  have point (y) (p : K y ≠ 0) :
      100*emptyAt L y + 90*single L y + spare L y + lost L j y +
      sumI (fun k => give L (axisFee L j) 0 (extra L j) k y) ≤
      120*occupied L y + 20*miss L y + sumI (fun k => draw L (fun _ => 110) k y) := by
    by_cases z : count L y = 0
    · obtain ⟨k,g⟩ := live_at h z
      have y1 : crowd L y = 1 := by
        have f := point_lower (fun t => K t * multiple L t) y
        change _ ≤ subtotal K (multiple L) at f
        have := (crowd_size w g).1
        rw [m,show K y = 1 by have := s.binary y; omega,Nat.one_mul] at f
        simp [multiple,z] at f; omega
      have price (l) : give L (axisFee L j) 0 (extra L j) l y =
          (if spare L y < 10 then 10-spare L y else 20)*vote L y l := by
        by_cases a : serves L l y
        · by_cases q : spare L y < 10
          · simp [give,z,extra,q]
          have t : x=y := Classical.byContradiction fun e => by
            have := pair s n p e (spare L); omega
          have f := High.only s m p z a (t ▸ u)
          simp [give,z,extra,q,f]
        simp [give,vote,a]
      rw [funext price,sumI_mul,Front.take _ z]
      change _ + _ * crowd L y ≤ _
      have f := account L y
      simp [occupied,emptyAt,single,lost,z,y1,miss] at f ⊢
      split <;> split <;> omega
    have f := bill w j z
    have t := account L y
    simp [emptyAt,occupied,z] at t ⊢; omega
  have v := census_mono 1 1 (fun y =>
    show K y * (100*emptyAt L y + 90*single L y + spare L y + lost L j y +
        sumI fun k => give L (axisFee L j) 0 (extra L j) k y) ≤
      K y * (120*occupied L y + 20*miss L y + sumI fun k => draw L (fun _ => 110) k y) from by
        by_cases p : K y = 0
        · simp [p]
        exact Nat.mul_le_mul_left _ (point y p))
  simp only [Nat.mul_add,Nat.mul_left_comm (K _) 100,Nat.mul_left_comm (K _) 90,
    Nat.mul_left_comm (K _) 120,Nat.mul_left_comm (K _) 20,census_add,census_mul] at v
  unfold subtotal at *
  dsimp only at b
  omega

end Ternary.Active.Refine.Foot.Offset.HubTight
