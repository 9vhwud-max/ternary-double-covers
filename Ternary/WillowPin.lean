import Ternary.WillowFour

/-! All seven low contributions meet at a unique weak letter. -/
namespace Ternary.Willow
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

def pin (j : I) : Probe :=
  fun x k => if k=1 then 1-bit x j else if k=2 then 1 else 0

theorem bitTwo (x : Box 6) (s : I) : bit x s=0 ∨ bit x s=1 := by
  unfold bit; cases axis x s <;> simp [isPair]

variable {L : List (Box 6)} {s t j : I} {u v : Letter}

theorem pin_add (L : List (Box 6)) (s t j : I) (u v : Letter) :
    inspect L s u t v (pin j) + inspect L s u t v (col j) =
    inspect L s u t v wt1 + inspect L s u t v wt2 := by
  simp only [inspect,← total_plus]
  apply congrArg (total L); funext x
  simp only [← Nat.mul_add,pin,col,wt1,wt2]
  rcases bitTwo x j with p|p <;> simp only [p] <;> split <;> simp_all

theorem pin_key {m y w : Letter → Nat} (p : Ration m 65 41)
    (q : Ration y 24 12) (r : Ration w 7 7)
    (lo : ∀ v, 21 ≤ m v) (hi : ∀ v, m v ≤ 22 → y v = 9)
    (z : ∀ v, m v=21 → w v=0) (v : Letter) :
    (m v=21 ∧ w v=0) ∨ (m v=23 ∧ w v=7) := by
  have a := p.sum; have b := q.sum; have c := r.sum
  have := lo 0; have := lo 1; have := lo 2
  have g : m 0=23 ∨ m 1=23 ∨ m 2=23 := by
    by_cases x : m 0=23
    · exact Or.inl x
    by_cases y' : m 1=23
    · exact Or.inr (Or.inl y')
    by_cases t : m 2=23
    · exact Or.inr (Or.inr t)
    have := hi 0 (by omega); have := hi 1 (by omega); have := hi 2 (by omega)
    omega
  rcases g with e|e|e
  · have := z 1 (by omega); have := z 2 (by omega)
    rcases three_letters v with rfl|rfl|rfl <;> omega
  · have := z 0 (by omega); have := z 2 (by omega)
    rcases three_letters v with rfl|rfl|rfl <;> omega
  · have := z 0 (by omega); have := z 1 (by omega)
    rcases three_letters v with rfl|rfl|rfl <;> omega

theorem pin_total (d : Place L s u t (.main j)) :
    Ration (fun v => inspect L s u t v (pin j)) 7 7 := by
  cases d with
  | @main a b c j f =>
    exact f.atJ (pin j) (fun a b c _ j =>
      if a+b+c+j=1 then 1-j else if a+b+c+j=2 then 1 else 0) (fun _ => rfl)

/-- A minimum section has a unique weak letter in each J direction:
the common four-face has size 23 there, and every one of the seven
small contributions is present there. -/
theorem pinned (h : Double L) (d : Place L s u t (.main j)) (v : Letter) :
    (inspect L s u t v wtSize=21 ∧ inspect L s u t v (pin j)=0) ∨
    (inspect L s u t v wtSize=23 ∧ inspect L s u t v (pin j)=7) := by
  have r := pin_total d
  cases d with
  | @main a b c j f =>
    obtain ⟨_,_,_,st,sj,_,_,_,_,_,_,_,_,_,tj,_⟩ := f.sep
    have p : Ration (fun v => inspect L s u t v wtSize) 65 41 :=
      f.atJ wtSize (fun _ _ _ _ _ => 1) (fun _ => rfl)
    have q : Ration (fun v => inspect L s u t v (col j)) 24 12 :=
      f.atJ (col j) (fun a b c _ j => if a+b+c+j=1 then j else 0) (fun _ => rfl)
    refine pin_key p q r (fun v => (law h st u v).floor) ?_ ?_ v
    · intro w n
      obtain ⟨_,b1,j1,_⟩ := right f h w
      exact (inside_four h st sj tj n b1 j1).1
    · intro w n
      obtain ⟨_,b1,j1,_⟩ := right f h w
      obtain ⟨e,k⟩ := inside_four h st sj tj (Nat.le_trans (Nat.le_of_eq n) (by decide)) b1 j1
      have := k n; have := pin_add L s t j u w
      omega

end Ternary.Willow
