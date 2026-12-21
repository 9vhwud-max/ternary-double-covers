import Ternary.HubTightCross
namespace Ternary.Active.Refine.Foot.Offset.HubTight
open Chart Lower Corner Cascade Toll Toll.Contact RG Front
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}


noncomputable def far (L : List (Box d)) (x : Window d) :=
  if near L x = 0 then occupied L x else 0

theorem clear (L : List (Box d)) (x : Window d) (g : serves L i x) :
    allAt i (fun y => 10*far L y*vote L y i) x ≤
    allAt i (fun y => 3*spare L y*vote L y i) x := by
  obtain ⟨u,z⟩ := g.2
  by_cases b : 10 ≤ spare L (put x i u)
  · have cap (v : Cut) : far L (put x i v) ≤ 1 := by
      unfold far occupied; (repeat' split) <;> omega
    obtain ⟨a,c,d,_,_,r⟩ := arrange (fun _ => 0) u
    have o : far L (put x i u)=0 := by simp [far,occupied,z]
    have := cap a; have := cap c; have := cap d
    simp only [allAt,←r,o,vote,keep g,ite_true,Nat.mul_one]; omega
  have t := ((gold ((pure_of_small z (keep g u) (by omega)).1))).1.1
  have f (v : Cut) : far L (put x i v)=0 := by
    have e : ∃ j, OnWeak L j (put x i v) := ⟨i,(Front.fixed L i x v).mpr
      ((Front.fixed L i x u).mp t)⟩
    simp [far,near,e]
  simp [allAt,sum4,sum3,f]

theorem direct (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0) :
    4*census 1 1 K ≤ 4*subtotal K (near L) + subtotal K (spare L) +
      2*subtotal K (single L) := by
  let f (j) (y) := 10 * far L y * vote L y j
  let g (j) (y) := 3 * spare L y * vote L y j
  have e (j) : subtotal K (f j) ≤ subtotal K (g j) := by
    apply along_closed s.closed j
    · intro x n; simp [f,vote,n]
    intro x
    by_cases t : serves L j x
    · exact clear _ _ t
    have no (u) : ¬ serves L j (put x j u) := fun h => t
      (by simpa only [put_twice,put_back] using keep h (axis x j))
    simp [f,vote,no,allAt,sum4,sum3]
  have sum := sumI_mono e
  simp only [subtotal] at sum
  rw [←census_sumI 1 1 (fun j x => K x * f j x),
    ←census_sumI 1 1 (fun j x => K x * g j x)] at sum
  have p (y) :
      20*K y + sumI (fun j => K y * g j y) ≤
      20*(K y * near L y) + 5*(K y * spare L y) + 10*(K y * single L y) +
        sumI (fun j => K y * f j y) := by
    by_cases n : K y = 0
    · simp [n,sumI_zero]
    have k : K y=1 := by have := s.binary y; omega
    simp only [f,g,k,Nat.one_mul,sumI_mul]
    change 20 * 1 + 3 * spare L y * crowd L y ≤ _ + 10 * far L y * crowd L y
    by_cases z : count L y = 0
    · obtain ⟨j,u⟩ := live_at h z
      have v := point_lower (fun y => K y * multiple L y) y
      change _ ≤ subtotal K (multiple L) at v
      rw [m,k,Nat.one_mul] at v
      simp [multiple,z] at v
      have one : crowd L y=1 := by have := (crowd_size w u).1;omega
      rw [one]
      by_cases lo : spare L y < 10
      · have t : ∃ j, OnWeak L j y := ⟨j,(gold (pure_of_small z u lo).1).1.1⟩
        rw [near,ite_eq_left t];omega
      omega
    have active : ∃ j, serves L j y := by
      cases s.connected _ n with
      | here => exact ⟨i,s.direction⟩
      | step _ t v => exact ⟨_,keep t v⟩
    obtain ⟨j,u⟩ := active
    have := (crowd_size w u).1
    have sp := account L y
    simp [emptyAt,z] at sp
    rw [show spare L y=0 by omega]
    by_cases no : near L y = 0
    · simp [far,no,occupied,z,single,show 0<count L y by omega]
      split <;> omega
    omega
  have u := census_mono 1 1 p
  simp only [census_add,census_mul] at u
  unfold subtotal at *
  omega

end Ternary.Active.Refine.Foot.Offset.HubTight
