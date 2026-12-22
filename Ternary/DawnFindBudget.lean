import Ternary.DawnFindTable
namespace Ternary.DawnFind
open Lower CometCore Beacon CometInd SupportCode
open Chart (total_le total_plus total_scale total_const)
set_option maxHeartbeats 2000000

variable {d : Nat} {A : List (Box d)} {w : Box d}

theorem touched (a b : Box d) (i : Fin d) :
    adj a b ≤ touch (heads i a) (heads i b) := by
  unfold adj touch
  split
  · next h =>
    obtain ⟨x,z⟩ := h
    have e : ∃ j, (heads i a).hit j * (heads i b).hit j ≠ 0 := by
      refine ⟨Chart.axis x i, ?_⟩
      intro no
      unfold inter at z; unfold heads at no
      rw [extract a x i,extract b x i] at z
      exact z (by rw [Nat.mul_mul_mul_comm,no,Nat.zero_mul])
    rw [ite_eq_left e];omega
  · omega

theorem sideEdges (L : List (Box d)) (i : Fin d) :
    CometInd.edges L ≤ duos (L.map (heads i)) touch := by
  unfold CometInd.edges
  induction L with
  | nil => exact Nat.le_refl _
  | cons b L ih =>
    rw [List.map_cons,duos,duos]
    have p := total_le L (adj b) (fun c => touch (heads i b) (heads i c))
      (fun c _ => touched b c i)
    have g : total (L.map (heads i)) (touch (heads i b)) =
        total L (fun c => touch (heads i b) (heads i c)) := by simp [total,Function.comp_def]
    rw [g]
    exact Nat.add_le_add p ih

private theorem pick (i : Fin d) (s : Side) (e : s ∈ A.map (heads i)) :
    ∃ b B, A.Perm (b::B) ∧ heads i b = s ∧
      B.map (heads i) = (A.map (heads i)).erase s := by
  induction A with
  | nil => contradiction
  | cons b A ih =>
    rw [List.map_cons] at e
    by_cases a : heads i b = s
    · exact ⟨b,A,List.Perm.refl _,a,by simp [a]⟩
    obtain ⟨c,C,p,m,q⟩ := ih ((List.mem_cons.mp e).resolve_left (fun t => a t.symm))
    refine ⟨c,b::C,(p.cons b).trans (List.Perm.swap _ _ _),m,?_⟩
    rw [List.map_cons,List.map_cons,List.erase_cons_tail (by simpa using a),q]

/-- One occurrence disjoint from the missing root costs only one box;
charge the remaining double region to intersections in its complement. -/
theorem isolated (h : Rooted A [w]) {b : Box d} {B : List (Box d)}
    (s : A.Perm (b::B)) (q : adj w b = 0) :
    bill A ≤ 2^d + bill B := by
  have y : inner A = fun t => hit b t + inner B t := by
    funext t
    have x := h.hits t
    have u := h.odd t
    have k : tally A t = hit b t + tally B t := by
      rw [permTally s];simp [tally]
    have v : tally [w] t = hit w t := by simp [tally]
    have z : hit w t * hit b t = 0 := by
      by_cases z : hit w t * hit b t = 0
      · exact z
      have e : live w b := ⟨t,z⟩
      rw [adj,ite_eq_left e] at q
      contradiction
    unfold inner
    rcases hitBit b t with j|j <;>rw [j] at z ⊢ <;>simp at z <;>omega
  have f (x : Window d) : load A x ≤ oddHit x b + load B x := by
    unfold load oddHit
    rw [y,mass_add,mass_hit];omega
  have z := census_mono 1 1 f
  rw [census_add,odd_count] at z
  exact z

theorem cheap (h : Rooted A [w]) (n : A.length = 5) (i : Fin d)
    (q : budget (heads i w) (A.map (heads i)) = true) : Safe A := by
  obtain ⟨s,e,j⟩ := List.any_eq_true.mp q
  obtain ⟨b,B,p,y,l⟩ := pick i s e
  obtain ⟨u,k⟩ := of_decide_eq_true j
  have m := touched w b i
  rw [y,u] at m
  have a := isolated h p (by omega)
  have g := sideEdges B i
  rw [l] at g
  have f (t) : tally B t ≤ 2 := by
    have t' := h.hits t
    rw [permTally p,show tally (b::B) t = hit b t + tally B t by simp [tally]] at t'
    omega
  have z := internal f
  have t := Nat.mul_le_mul_left (2^d) (Nat.le_trans g k)
  rw [Safe,n];omega

end Ternary.DawnFind
