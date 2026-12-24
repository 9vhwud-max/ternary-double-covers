import Ternary.TiliaFormula

/-! The sharp bound stated on the original list of ternary boxes. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Wall Elm CometCore
open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}
variable {d : Nat}

def omitted : {d : Nat} → Box d → W
  | 0, _ => fun _ => 0
  | n+1, b => put (omitted b.2) n (match b.1 with
    | .one v | .omitOne v => v)

theorem eval_box {b : Box d} (p : AllPair b) (w : W) :
    hit b (proj d w) = hitOn (axes d) (omitted b) w := by
  induction d with
  | zero => rfl
  | succ n ih =>
    obtain ⟨s,t⟩ := b
    cases s with
    | one _ => contradiction
    | omitOne v =>
      have b := ih (b:=t) p
      have e : Agree (axes n) (put (omitted t) n v) (omitted t) := by
        intro i hi;have := axes_mem.mp hi
        exact ite_eq_right (by omega : n ≠ i)
      simp only [hit,proj,Side.hit,axes,hitOn,omitted,b,agree_hit e,
        show put (omitted t) n v n = v from ite_eq_left rfl]
      by_cases x : w n = v <;> simp [x,Ne.symm]

variable {G : List (Box d)}

theorem eval_list (p : Pure G) (w : W) :
    tally G (proj d w) = freq (axes d) (G.map omitted) w := by
  unfold tally freq total
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x hx => eval_box (p x hx) w)

theorem valid_list (p : Pure G) (h : Twice G) :
    Valid (axes d) (G.map omitted) := by
  intro w;rw [←eval_list p];exact h _

theorem count (p : Pure G) (h : Twice G) :
    2*CometCore.bill G = 2^d*G.length + 2*supportLines (axes d) (G.map omitted) := by
  have hv := valid_list p h
  have eq (w) : 2*inner G (proj d w) = freq (axes d) (G.map omitted) w := by
    rw [←eval_list p,inner];have := h (proj d w);omega
  have e := bill_identity (inner G) hv eq
  rw [List.length_map] at e
  rw [supportLines_eq hv (axes_nodup d)];exact e

theorem upper (p : Pure G) (h : Twice G) (ne : 0 < G.length) :
    7*CometCore.bill G + 9*2^d ≤ 8*(G.length*2^d) := by
  have u := line_bound (valid_list p h) (axes_nodup d) (by simpa using ne)
  rw [List.length_map,axes_len] at u
  have e := count p h
  rw [Nat.mul_comm G.length]
  omega

theorem sharp (s : Nat) :
    ∃ G : List (Box (4*s)), Pure G ∧ Twice G ∧ G.length = 7*s+2 ∧
      7*CometCore.bill G + 9*2^(4*s) = 8*(G.length*2^(4*s)) := by
  obtain ⟨G,p,h,m,t⟩ := Elm.amplify s
  exact ⟨G,p,h,m,by rw [m,t];grind⟩

theorem safe (p : Pure G) (h : Twice G) (q : d ≤ 6 ∨ G.length ≤ 12) :
    CometCore.bill G ≤ G.length*2^d := by
  have hv := valid_list p h
  have e := count p h
  have u := Ternary.Tilia.compare hv (axes_nodup d) (by simpa [axes_len] using q)
  have m := twice_supportSize hv (axes_nodup d)
  rw [axes_len,List.length_map] at m
  rw [Nat.mul_comm G.length]
  omega

end Ternary.Tilia
