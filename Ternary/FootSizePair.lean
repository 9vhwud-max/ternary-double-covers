import Ternary.FootSizeGrid

/-! A pair of directions uses at least twice as many positive positions
as chosen lines. Crucial inputs: holes cannot be shared by two chosen
lines, and a line with odd field cannot contain two holes. -/
namespace Ternary.Active.Refine.Foot
open Lower Chart SmallGrid
variable {d : Nat} {L : List (Box d)} {P : Window d → Nat}
    {M : Fin d → Window d → Nat} {i j : Fin d}

private theorem four_mono {f g : Cut → Nat} (h : ∀ u, f u ≤ g u) : sum4 f ≤ sum4 g :=
  Nat.add_le_add (h none) (Nat.add_le_add (Nat.add_le_add (h (some 0)) (h (some 1))) (h (some 2)))

private theorem same_row (f : Window d → Nat) (c : Window d) (i : Fin d) (u : Cut) :
    allAt i f (put c i u) = allAt i f c := by simp only [allAt,sum4,sum3,put_twice]

theorem perp (g : Grid L P M) (h : Double L) (ij : i≠j) (c : Window d)
    (many : 3≤allAt j (allAt i (M i)) c) : allAt i (allAt j (M j)) c ≤ 1 := by
  let A (v) := allAt i (M i) (put c j v)
  let B (u) := allAt j (M j) (put c i u)
  change 3 ≤ sum4 A at many
  change sum4 B ≤ 1
  have lower (v) : A v ≤ field L i (put c j v) % 2 := by
    by_cases n : A v=0
    · omega
    rw [(g.active i (put c j v) n).1]
    have := g.marks i (put c j v)
    unfold A; omega
  have odd (v : Cut) : field L i (put c j v)%2=1 := by
    have p := field_line L c i j ij
    have x := four_mono lower
    simp only [sum4,sum3] at p x many
    cases v with
    | none => omega
    | some t =>
      rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with e|e|e <;> subst t <;> omega
  have balance (u v) : A v + M j (put (put c i u) j v) ≤ 1 := by
    let x := put (put c i u) j v
    have e : A v = allAt i (M i) x := by
      unfold x A; rw [put_comm _ _ _ _ _ ij,same_row]
    by_cases z : M j x = 0
    · rw [e,z,Nat.add_zero]
      have := g.marks i x; omega
    have one := g.one i j ij x (g.marked j x z)
    obtain ⟨a,b,q,_,_,r⟩ := arrange (fun _ => 0) (axis x j)
    have eq := r (fun t => M j (put x j t))
    rw [put_back] at eq
    change _ = allAt j (M j) x at eq
    change A v + M j x ≤ 1
    omega
  by_cases any : ∃ u, 0<B u
  · obtain ⟨u,hu⟩ := any
    obtain ⟨v,hv⟩ : ∃ v, A v=0 := by
      apply Classical.byContradiction
      intro no
      have z (t) : M j (put (put c i u) j t)=0 := by
        have := balance u t
        have : A t≠0 := fun e => no ⟨t,e⟩
        omega
      simp [B,allAt,sum4,sum3,z] at hu
    apply Nat.le_trans _ (odd_unique h i (put c j v) (odd v))
    apply four_mono
    intro w
    have r : B w ≤ 1 := by
      have := g.marks j (put c i w)
      unfold B; omega
    by_cases bw : B w = 0
    · omega
    have nz : M j (put (put c i w) j v) ≠ 0 := by
      obtain ⟨a,b,q,_,_,e⟩ := arrange (fun _ => 0) v
      have s := e A
      have t := e (fun y => M j (put (put c i w) j y))
      change _ = B w at t
      have := balance w a
      have := balance w b
      have := balance w q
      omega
    rw [put_comm _ _ _ _ _ (Ne.symm ij),emptyAt,ite_eq_left (g.marked j _ nz)]
    exact r
  have z (u) : B u = 0 := Nat.eq_zero_of_not_pos fun e => any ⟨u,e⟩
  simp [sum4,sum3,z]


private theorem surface_count (A B : Cut → Nat) (p : Cut → Cut → Nat)
    (bound : ∀ u v, p u v ≤ 1)
    (sa : ∀ v, A v=0 ∨ (A v=1 ∧ 3 ≤ sum4 (fun u => p u v)))
    (sb : ∀ u, B u=0 ∨ (B u=1 ∧ 3 ≤ sum4 (p u)))
    (ac : 3 ≤ sum4 A → sum4 B ≤ 1) (bc : 3 ≤ sum4 B → sum4 A ≤ 1) :
    2*(sum4 A+sum4 B) ≤ sum4 (fun u => sum4 (p u)) := by
  have ar (v) : 3*A v ≤ sum4 (fun u => p u v * A v) := by
    rcases sa v with z|⟨e,n⟩
    · rw [z]; omega
    simpa only [e,Nat.mul_one] using n
  have bs (u) : 3*B u ≤ sum4 (fun v => p u v * B u) := by
    rcases sb u with z|⟨e,n⟩
    · rw [z]; omega
    simpa only [e,Nat.mul_one] using n
  have both (u v) : p u v*A v + p u v*B u ≤ p u v + A v*B u := by
    have := bound u v
    rcases sa v with z|⟨z,_⟩ <;> rcases sb u with w|⟨w,_⟩ <;>
      simp only [z,w,Nat.mul_one,Nat.mul_zero] <;> omega
  have rs : sum4 A * sum4 B ≤ sum4 A + sum4 B := by
    by_cases a : 3 ≤ sum4 A
    · have := Nat.mul_le_mul_left (sum4 A) (ac a)
      omega
    by_cases b : 3 ≤ sum4 B
    · have := Nat.mul_le_mul_right (sum4 B) (bc b)
      omega
    rcases (show sum4 A=0 ∨ sum4 A=1 ∨ sum4 A=2 by omega) with v|v|v <;>
      rw [v] <;> omega
  have r := four_mono ar
  have s := four_mono bs
  have t := four_mono fun u => four_mono (both u)
  simp only [sum4,sum3,Nat.add_mul,Nat.mul_add] at r s t rs ⊢
  omega

theorem Grid.pair_limit (h : Double L) (g : Grid L P M) (ij : i≠j) :
    2*(census 1 1 (M i) + census 1 1 (M j)) ≤ census 1 1 P := by
  have row (x) : 2*(allAt j (allAt i (M i)) x + allAt i (allAt j (M j)) x) ≤
      allAt i (allAt j P) x := by
    apply surface_count (fun v => allAt i (M i) (put x j v))
      (fun u => allAt j (M j) (put x i u))
      (fun u v => P (put (put x i u) j v)) (fun _ _ => g.bin _) _
      (fun u => g.marks j (put x i u)) (perp g h ij x) (perp g h (Ne.symm ij) x)
    intro v
    simpa only [allAt,sum4,sum3,put_comm _ _ _ _ _ ij] using g.marks i (put x j v)
  have s := census_mono 1 1 row
  rw [census_mul,census_add,average,average,average,average,average,average] at s
  omega

end Ternary.Active.Refine.Foot
