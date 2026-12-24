import Ternary.SpruceLight

/-! One anchored child and two ordinary children at every noncentral axis. -/
namespace Ternary.Spruce
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


variable {L : List (Box 5)} {s i j k l : Fin 5}

private theorem distribute {a b c p q r : Nat}
    (t : a+b+c=3) (u : p+q+r=8)
    (a0 : a ≠ 1) (b0 : b ≠ 1) (c0 : c ≠ 1)
    (p0 : p ≠ 1) (q0 : q ≠ 1) (r0 : r ≠ 1)
    (x : (a+p)%2=1) (y : (b+q)%2=1) (z : (c+r)%2=1)
    (e : p ≤ 4) (g : q ≤ 4) (h : r ≤ 4) :
    ((a=3 ∧ p=2) ∨ (a=0 ∧ p=3)) ∧
    ((b=3 ∧ q=2) ∨ (b=0 ∧ q=3)) ∧
    ((c=3 ∧ r=2) ∨ (c=0 ∧ r=3)) := by omega

theorem Net.signal (n : Net L s i j k l) : Signal L i j k l s := by
  have g := n.reverse.frame
  obtain ⟨q,p,r,u,hs,hj,hl,hk,fr⟩ := Zinc.remaining g
  have m := cut L g hj hs hl hk
  rw [show old L j s l k=pn by
    simp [old,pn,n.radial,Xij_symm L j s,n.jl,n.jk,Xij_symm L l k,n.kl]] at m
  obtain ⟨si,sj,sk,sl,ij,ik,il,_⟩ := n.frame
  have xi := n.blank i (Ne.symm si)
  have xj := n.blank j (Ne.symm sj)
  have z (v : Fin 3) : C (restrictList L i v) 0=0 := by
    have b := one_cut L i v
    rw [n.noPoints,xi] at b; omega
  have r0 (v : Fin 3) : Xi (restrictList L i v) r=0 := by
    rw [← one_eq L v il hl]
    have t := Y_cap L i l il v
    rw [n.blank l (Ne.symm sl),n.il] at t; omega
  have u0 (v : Fin 3) : Xi (restrictList L i v) u=0 := by
    rw [← one_eq L v ik hk]
    have t := Y_cap L i k ik v
    rw [n.blank k (Ne.symm sk),n.ik] at t; omega
  have odd (v : Fin 3) : (Y L i s v+Y L i j v)%2=1 := by
    have w := odd_row n.cov n.noPoints i xi v
    rw [sumY,← sum_Xi,four_sum fr,r0 v,u0 v,← one_eq L v ij hj,
      ← one_eq L v (Ne.symm si) hs] at w
    omega
  have us := Y_sum L i s (Ne.symm si)
  have uj := Y_sum L i j ij
  simp only [sum3,n.hub,Xij_symm L i s,n.radial,xj,n.ij] at us uj
  have cap (v : Fin 3) : Y L i j v ≤ 4 := by
    have t := Y_cap L i j ij v; rw [xj,n.ij] at t; omega
  have ne := Y_ne_one n.cov n.noPoints i xi
  have d := distribute us uj (ne s 0) (ne s 1) (ne s 2) (ne j 0) (ne j 1) (ne j 2)
    (odd 0) (odd 1) (odd 2) (cap 0) (cap 1) (cap 2)
  have pick (a b c : Fin 3)
      (aa : Y L i s a=3 ∧ Y L i j a=2)
      (ab : Y L i s b=0 ∧ Y L i j b=3)
      (ac : Y L i s c=0 ∧ Y L i j c=3)
      (mx : Mix pn (arm L i j k l s)
        (edges (restrictList L i a) p q r u)
        (edges (restrictList L i b) p q r u)
        (edges (restrictList L i c) p q r u)) : Signal L i j k l s := by
    rw [one_eq L a (Ne.symm si) hs,one_eq L a ij hj] at aa
    rw [one_eq L b (Ne.symm si) hs,one_eq L b ij hj] at ab
    rw [one_eq L c (Ne.symm si) hs,one_eq L c ij hj] at ac
    exact light n hs hk fr (z b) ab.2 ab.1 (r0 b) (u0 b)
      (minimumA (restrict_double n.cov i a) fr (z a) aa.2 aa.1 (r0 a) (u0 a))
      (minimumB (restrict_double n.cov i c) fr (z c) ac.2 ac.1 (r0 c) (u0 c)) mx
  rcases d with ⟨da|da,db|db,dc|dc⟩ <;> try omega
  · exact pick 0 1 2 da db dc m
  · exact pick 1 2 0 db dc da m.turn
  · exact pick 2 0 1 dc da db m.turn.turn

def friction (a b c : Six) :=
  (fromSide a && toSide b) || (fromHub a && toHub c)

/-- The forbidden pattern is a clash of actual support, not just an
inequality on expectations or a constraint on the rank totals. -/
theorem Net.cross (n : Net L s i j k l) :
    friction (arm L i j k l s) (arm L k l i j s) (arm L s i k l j)=false := by
  have x := n.signal
  have y := n.mirror.signal
  have z := n.central
  apply Bool.eq_false_iff.mpr
  intro t
  simp only [friction,Bool.or_eq_true,Bool.and_eq_true] at t
  rcases t with (⟨u,v⟩|⟨u,v⟩)
  · exact y.2.2.2 v (x.2.1 u)
  · exact z.2 v (x.2.2.1 u)

end Ternary.Spruce
