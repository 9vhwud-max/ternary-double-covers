import Ternary.PloverLetter

/-! Exact comparison of the two product operators. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

variable {a : Nat} {i j : Fin d} {f : Weight d}

theorem Link.blur (h : Link a b e i f) (ne : i ≠ j) :
    Link a b e i (mist a j f) := by
  intro v hv
  have hw (z : Fin 3) : overlap (axis (turn v j z) i) (axis b i) = 1 := by
    unfold turn; rw [axis_put_other _ _ _ _ (Ne.symm ne),hv]
  have e0 := h _ (hw 0)
  have e1 := h _ (hw 1)
  have e2 := h _ (hw 2)
  have ex := h v hv
  have ht := congrArg (fun n : Nat => (a-1)^2*n) ex
  have hu := congrArg (fun n : Nat => a*n) e0
  have hv1 := congrArg (fun n : Nat => a*n) e1
  have hv2 := congrArg (fun n : Nat => a*n) e2
  simp only [mist,pulse,sum3,turn_comm _ ne,turn_flip _ _ ne] at ht hu hv1 hv2 ⊢
  grind

theorem Link.fog (h : Link a b e i f) (hi : i ∉ J) :
    Link a b e i (Plover.fog a J f) := by
  induction J with
  | nil => exact h
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hi
    exact (ih hi.2).blur hi.1

def gain (a : Nat) (b e : Box d) : List (Fin d) → Nat
  | [] => 1
  | i::l => price a b e i * gain a b e l

/-- On the marks of b, the ternary noise on the test box e agrees, up to a
constant depending only on the two labels, with a squared reversible step. -/
theorem intertwine (hj : J.Nodup) (links : ∀ i∈J, Link a b e i f)
    (hv : vol c b = 1) :
    cubeMass a ^ J.length * fog a J f c = gain a b e J * echo a b J f c := by
  induction J generalizing c with
  | nil => simp [fog,gain,echo,shake]
  | cons i l ih =>
    obtain ⟨hl,hn⟩ := List.nodup_cons.mp hj
    have hx := (links i List.mem_cons_self).fog hl c (vol_compatible hv i)
    have hy (j : Fin d) (hj : j∈l) := links j (List.mem_cons_of_mem _ hj)
    have hu := ih hn hy hv
    have hw := ih (c:=flip b c i) hn hy (by rw [vol_flip,hv])
    rw [List.length_cons,Nat.pow_succ,fog,gain,echo_step]
    unfold pulse at hx ⊢
    have := congrArg (fun n : Nat => cubeMass a^l.length*n) hx
    have := congrArg (fun n : Nat => price a b e i*fixedMass a*n) hu
    have := congrArg (fun n : Nat => price a b e i*(2*a)*n) hw
    grind

theorem gain_value (a : Nat) (b e : Box d) (J : List (Fin d)) :
    ∃ s, J.length = s+distance J b e ∧
      gain a b e J = fixedMass a^s * cubeMass a^(distance J b e) := by
  induction J with
  | nil => exact ⟨0,rfl,by simp [gain,distance]⟩
  | cons i l ih =>
    obtain ⟨s,hs,hg⟩ := ih
    have hd : diff (axis b i) (axis e i) = 0 ∨ diff (axis b i) (axis e i) = 1 := by
      cases axis b i <;> cases axis e i <;> simp [diff] <;> exact Classical.em _
    have hdis : distance (i::l) b e = diff (axis b i) (axis e i) + distance l b e := by
      simp only [distance,total_cons]
    rcases hd with h|h
    · refine ⟨s+1,by rw [hdis,h,List.length_cons,hs]; omega,?_⟩
      rw [hdis,h,gain,hg,Nat.pow_succ]
      unfold price; rw [h]; grind
    · refine ⟨s,by rw [hdis,h,List.length_cons,hs]; omega,?_⟩
      rw [hdis,h,gain,hg,Nat.add_comm 1,Nat.pow_succ]
      unfold price; rw [h]; grind

end Ternary.Plover
