import Ternary.VioletTariff

/-! Synchronize all nine intersections; the one-axis case fails by parity. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t c b i j : I} {u : Letter} {q : Tint}

theorem synchronized (h : Double L) (x : Full L s) (y : Full L t)
    (ne : s ≠ t) :
    ∃ q, (∀ u, Place L s u t q) ∧ ∀ v, Place L t v s q := by
  obtain ⟨q,a⟩ := linked h (x 0) ne
  have z (v) := reverse h (y v) ne.symm a
  exact ⟨q,fun u => reverse h (x u) ne ((z 0).link h),z⟩

theorem y_center (p : Frame L s u b c t i j) : Y L s t u = 3 := by
  have st := p.sep.2.2.1
  have g := p.cost (fun a b c i j => if a+b+c+i+j=1 then c else 0)
  suffices Y L s t u = row L s u b c t i j
      (fun a b c i j => if a+b+c+i+j=1 then c else 0) by exact this.trans g
  unfold Y row
  apply congrArg (total L); funext x
  have := p.sep.mass x
  simp only [bit] at this ⊢
  simp only [st,ite_false]
  have cast (n s a b t i j d : Nat) (h : n=s+a+b+t+i+j) :
      (if n=s+1 then d*t else 0) = d*(if a+b+t+i+j=1 then t else 0) := by
    by_cases w : n=s+1
    · have l : a+b+t+i+j=1 := by omega
      simp [l,w]
    · have l : a+b+t+i+j≠1 := by omega
      simp [l,w]
  exact cast _ _ _ _ _ _ _ _ this

theorem blank_axis (h : Double L) (x : Full L t) : Xi L t = 0 := by
  have a (v : Letter) : C (restrictList L t v) 0 = 0 :=
    (minimum_ranks (restrict_double h t v) (x v)).1
  have p := together L t (Joint.zero 5)
  rw [sum3,freq_zero,freq_zero,freq_zero,freq_one,a,a,a] at p
  omega

theorem no_center_pair (h : Double L) (y : Full L t) (ne : s ≠ t)
    (w : ∀ u, Place L s u t .hub) : False := by
  have g (v : Letter) : Y L s t v = 3 := by
    cases w v with
    | hub p => exact y_center p
  have a := Y_sum L s t ne
  rw [sum3,g,g,g,blank_axis h y] at a
  omega

theorem paired_price (x : ∀ u, Place L s u t q) (y : ∀ v, Place L t v s q)
    (n : q ≠ .hub) : 6*need q ≤ 8*L.length := by
  have w := cost_pair q L s t
  rw [(x 0).fee n,(x 1).fee n,(x 2).fee n,(y 0).fee n,(y 1).fee n,(y 2).fee n] at w
  omega

end Ternary.Violet
