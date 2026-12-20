import Ternary.FeedbackCore

/-! The integer separation of reciprocal sums improves the five-axis
component bound. A surplus from lines with several owners survives. -/
namespace Ternary.Active.Refine
open Lower Chart
variable {d : Nat} {L : List (Box d)} {i : Fin d}

private theorem tab : ∀ a b c : Fin 5,
    let p := a.val+1
    let q := b.val+1
    let r := c.val+1
    let S := 60/p + 60/q + 60/r
    (36 ≤ S) ∧ (p+q+r ≤ 12 → 45 ≤ S) ∧ (p+q+r ≤ 11 → 50 ≤ S) ∧
    (p+q+r ≤ 9 → 60 ≤ S) ∧ (p+q+r ≤ 7 → 80 ≤ S) := by decide +kernel

/-- The charge made *per serving line* at a hole. -/
def billAt (t s : Nat) :=
  if t = 1 then (if s ≤ 2 then 80 else if s = 3 then 60 else 50)
  else if t = 2 then 45 else 36

private theorem values {p q r t s : Nat}
    (a : 1 ≤ p ∧ p ≤ 5) (b : 1 ≤ q ∧ q ≤ 5) (c : 1 ≤ r ∧ r ≤ 5)
    (e : t+s ≤ 5) (u : t+(p+q+r) ≤ 4*t + 2*s) :
    billAt t s ≤ 60/p + 60/q + 60/r := by
  have h := tab ⟨p-1,by omega⟩ ⟨q-1,by omega⟩ ⟨r-1,by omega⟩
  simp only [Nat.sub_add_cancel a.1,Nat.sub_add_cancel b.1,Nat.sub_add_cancel c.1] at h
  unfold billAt
  repeat' first | split | omega

noncomputable def demand (L : List (Box d)) (i : Fin d) (c : Window d) :=
  if count L c = 0 then billAt (crowd L c) (sumI (rival L i c)) * vote L c i else 0

private noncomputable def give (L : List (Box d)) (i : Fin d) (c : Window d) :=
  if count L c = 0 then 0 else 60 / crowd L c * vote L c i

theorem clearing (h : Double L) (w : Five L) (i : Fin d) (c : Window d) :
    allAt i (demand L i) c ≤ allAt i (give L i) c := by
  classical
  by_cases hi : serves L i c
  · obtain ⟨a,ha⟩ := hi.2
    let V (u) := put c i u
    obtain ⟨b,e,f,_,_,he⟩ := arrange (fun u => crowd L (V u)) a
    have every (g : Window d → Nat) : g (V a) + (g (V b) + g (V e) + g (V f)) = allAt i g c :=
      he (fun u => g (V u))
    have hx := odd_unique h i c hi.1.1
    rw [← every] at hx
    change count L (V a) = 0 at ha
    have hn : count L (V b) ≠ 0 ∧ count L (V e) ≠ 0 ∧ count L (V f) ≠ 0 := by
      simp only [emptyAt,ha,ite_true] at hx
      refine ⟨fun hh => ?_,fun hh => ?_,fun hh => ?_⟩ <;>
        simp only [hh,ite_true] at hx <;> omega
    have s := joint_count (keep hi a)
    have up := w i
    have p := pressure _ (keep hi a) ha
    have eq : allAt i (crowd L) (V a) = allAt i (crowd L) c := by
      simp only [allAt,sum4,sum3,V,put_twice]
    rw [eq,← every] at p
    have hv (u) : vote L (V u) i = 1 := ite_eq_left (keep hi u)
    rw [← every,← every]
    simp only [demand,give,ha,hn.1,hn.2.1,hn.2.2,ite_true,ite_false,hv,
      Nat.mul_one,Nat.zero_add,Nat.add_zero]
    exact values (crowd_size w (keep hi b)) (crowd_size w (keep hi e))
      (crowd_size w (keep hi f)) (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _))
        (Nat.le_trans s up)) p
  have hn (u) : vote L (put c i u) i = 0 := by
    apply ite_eq_right
    intro hs
    exact hi (by simpa only [put_twice,put_back] using keep hs (axis c i))
  simp [allAt,sum4,sum3,demand,hn]

noncomputable def due (L : List (Box d)) (c : Window d) :=
  sumI (fun i => demand L i c)

theorem pressure_budget (h : Double L) (w : Five L) :
    census 1 1 (due L) ≤ 60 * filled L := by
  have localSum (i : Fin d) : census 1 1 (demand L i) ≤ census 1 1 (give L i) := by
    have s := census_mono 1 1 (clearing h w i)
    rw [average,average] at s
    omega
  have e := sumI_mono localSum
  rw [← census_sumI 1 1 (demand L),← census_sumI 1 1 (give L)] at e
  apply Nat.le_trans e
  unfold filled; rw [← census_mul]
  apply census_mono
  intro c
  by_cases hz : count L c = 0
  · simp [give,hz,sumI_zero]
  simp only [give,hz,ite_false,occupied,Nat.mul_one,sumI_mul]
  exact Nat.div_mul_le_self _ _

noncomputable def multiple (L : List (Box d)) (c : Window d) :=
  if count L c = 0 ∧ 2 ≤ crowd L c then 1 else 0

theorem due_min (h : Double L) (c : Window d) :
    50*emptyAt L c + 40*multiple L c ≤ due L c := by
  by_cases hz : count L c = 0
  · obtain ⟨i,hi⟩ := live_at h hz
    have ht : 1 ≤ crowd L c := Nat.le_trans (by simp [vote,hi]) (sumI_ge (vote L c) i)
    let k := if crowd L c = 1 then 50 else if crowd L c = 2 then 45 else 36
    have e (j : Fin d) : k * vote L c j ≤ demand L j c := by
      rw [demand,ite_eq_left hz]
      apply Nat.mul_le_mul_right
      unfold k billAt
      repeat' first | split | omega
    have s := sumI_mono e
    rw [sumI_mul] at s
    apply Nat.le_trans _ s
    change _ ≤ k * crowd L c
    simp only [emptyAt,multiple,hz,ite_true,true_and,k]
    repeat' first | split | omega
  simp [multiple,emptyAt,hz]

theorem five_balance (h : Double L) (w : Five L) :
    5*holes L + 4*census 1 1 (multiple L) ≤ 6*filled L := by
  have e := Nat.le_trans (census_mono 1 1 (due_min h)) (pressure_budget h w)
  rw [census_add,census_mul,census_mul] at e
  unfold holes; omega

theorem five_bound (h : Double L) (w : Five L) :
    10*4^d + 8*census 1 1 (multiple L) ≤ 11*(2^d*L.length) := by
  have := five_balance h w
  obtain ⟨e,k⟩ := Dispatch.mass h
  omega

theorem ten_eleven (h : Double L) (w : Five L) : 10*2^d ≤ 11*L.length := by
  have s := five_bound h w
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos d)
  rw [Nat.mul_assoc,← Nat.mul_pow,Nat.mul_assoc,Nat.mul_comm L.length]
  exact Nat.le_trans (Nat.le_add_right _ _) s

theorem singleton_density (h : Double L) (w : Five L) (small : L.length < 2^d) :
    4*census 1 1 (multiple L) < holes L := by
  have s := five_balance h w
  obtain ⟨e,k⟩ := Dispatch.mass h
  have ht := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos d)
  rw [←Nat.mul_pow] at ht
  change 2^d*L.length < 4^d at ht
  omega

end Ternary.Active.Refine
