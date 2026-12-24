import Ternary.KestrelFragments

/-! The pinned face limits each letter and its complement at the same time. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

theorem Pin.pass (p : Pin L o s t j u v w a b c) {x : Box 6} (m : x ∈ L)
    (n : branch s t j x ≠ 0) :
    (back s t j x=1 → bit x a=1) ∧ (back s t j x=2 → bit x a=0) := by
  obtain ⟨i,k,l⟩ := branch_pass p.block p.small p.one p.weak m n
  exact p.law x m i k l

theorem Pin.project (p : Pin L o s t j u v w a b c) (f : Weight) :
    total L (fun x => f x * branch s t j x) ≤ cell L s t j u v w f := by
  apply total_le; intro x m
  by_cases e : branch s t j x=0
  · simp [e]
  obtain ⟨i,k,l⟩ := branch_pass p.block p.small p.one p.weak m e
  simp [i,k,l,(branch_mark p.block m e).1]

theorem Pin.caps (p : Pin L o s t j u v w a b c) :
    fragments L s t j 1 ≤ 3 ∧ fragments L s t j 2 ≤ 4 := by
  have n := p.one
  obtain ⟨_,_,g,q,_⟩ := J_cell p.block (show 0 < deg o s t j u v w by omega)
  rw [p.weak] at g q
  exact ⟨Nat.le_trans (p.project (rk s t j 1)) (Nat.le_of_eq g),
    Nat.le_trans (p.project (rk s t j 2)) (Nat.le_of_eq q)⟩

theorem Pin.share_bounds (p : Pin L o s t j u v w a b c) (i : Letter) :
    share L s t j a i ≤ 2 ∧ share L s t j a i ≤ fragments L s t j 1 ∧
    fragments L s t j 1 ≤ share L s t j a i + 1 := by
  have z := pin_two p.block p.one p.weak p.axes p.law i
  have r := p.project (fun x => ht x a i * rk s t j 1 x)
  have q := p.project (fun x => (1-ht x a i) * rk s t j 1 x)
  have e : total L (fun x => (1-ht x a i) * rk s t j 1 x * branch s t j x) +
      share L s t j a i = fragments L s t j 1 := by
    unfold share fragments; rw [← total_plus]
    apply congrArg (total L); funext x
    rcases hit_cases x a i with d|d <;> simp [onR,joinR,d]
  have f : cell L s t j u v w (fun x => (1-ht x a i) * rk s t j 1 x) +
      slotSum L s t j u v w a i (rk s t j 1) = count L s t j 1 u v w := by
    unfold slotSum count
    rw [← cell_add]; apply cell_eq; intro x _ _ _ _
    rcases hit_cases x a i with d|d <;> simp [d]
  have n := p.one
  have n1 := (J_cell p.block (show 0 < deg o s t j u v w by omega)).2.2.1
  rw [p.weak] at n1
  have d : share L s t j a i ≤ 2 := by
    rw [← z]; simp only [Nat.mul_assoc] at r; exact r
  omega

theorem Pin.share_sum (p : Pin L o s t j u v w a b c) :
    sum3 (share L s t j a)=2*fragments L s t j 1 := by
  change sum3 (fun i => total L (onR s t j a i)) = _
  rw [Sora.sum3tot]
  unfold fragments; rw [← total_scale]
  apply Sora.same; intro x m
  simp only [onR,sum_right,hit_sum]
  by_cases e : branch s t j x=0
  · simp [joinR,e]
  by_cases k : back s t j x=1
  · rw [(p.pass m e).1 k]
  simp [joinR,rk,mark,k]

end Ternary.Kestrel
