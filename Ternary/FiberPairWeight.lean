import Ternary.FiberPairBase

/-! Elementary intersection bounds for projected classes of omitted letters. -/
namespace Ternary.FiberPair
open Lower Chart
variable {I : Ax} {L : Fam} {i : Nat}

theorem wt_add (I : Ax) (f g : W → Nat) :
    weight I (fun x => f x + g x) = weight I f + weight I g := by
  suffices ∀ x, censusOn I (fun x => f x + g x) x = censusOn I f x + censusOn I g x from this _
  induction I with
  | nil => intros; rfl
  | cons _ _ ih => intro x; simp only [censusOn,sum3,ih]; omega

theorem wt_scale (I : Ax) (k : Nat) (f : W → Nat) :
    weight I (fun x => k*f x) = k*weight I f := by
  suffices ∀ x, censusOn I (fun x => k*f x) x = k*censusOn I f x from this _
  induction I with
  | nil => intros; rfl
  | cons _ _ ih => intro x; simp only [censusOn,sum3,ih,Nat.mul_add]

theorem wt_total (I : Ax) (L : Fam) (f : W → W → Nat) :
    weight I (fun x => total L (f x)) = total L (fun b => weight I (fun x => f x b)) := by
  induction L with
  | nil =>
    have he := wt_scale I 0 (fun _ => 1)
    simpa using he
  | cons b l ih => simp only [total_cons,wt_add,ih]

theorem wt_cons (I : Ax) (f : W → Nat) (hn : i ∉ I) :
    weight (i::I) f = sum3 (fun v => weight I (fun x => f (put x i v))) := by
  simp only [weight,censusOn,census_put _ _ _ hn]

theorem hit_bit (I : Ax) (b x : W) : hitOn I b x = 0 ∨ hitOn I b x = 1 := by
  induction I with
  | nil => exact .inr rfl
  | cons i I ih => rw [hitOn]; split <;> omega

theorem wt_hit (I : Ax) (hd : I.Nodup) (b : W) : weight I (hitOn I b) = 2^I.length := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp hd
    have f (u : Fin 3) :
        weight I (fun x => hitOn (i::I) b (put x i u)) =
        (if b i = u then 0 else 1)*2^I.length := by
      rw [←ih nd,←wt_scale]
      apply congrArg (weight I); funext x
      by_cases e : b i = u <;> simp [hitOn,show put x i u i = u from ite_eq_left rfl,hit_put hn,e]
    rw [wt_cons _ _ hn]
    rcases (show b i = 0 ∨ b i = 1 ∨ b i = 2 by omega) with e|e|e <;>
      simp only [sum3,f,List.length_cons,Nat.pow_succ] <;> simp [e] <;> omega

theorem wt_freq (I : Ax) (hd : I.Nodup) (L : Fam) :
    weight I (freq I L) = 2^I.length*L.length := by
  rw [show freq I L = (fun x => total L (fun b => hitOn I b x)) from rfl,
    wt_total I L (fun x b => hitOn I b x)]
  simp only [wt_hit _ hd,total_const]

def overlapN (I : Ax) (a b : W) :=
  weight I (fun x => hitOn I a x * hitOn I b x)

theorem ov_cons (hd : (i::I).Nodup) (a b : W) :
    overlapN (i::I) a b = (if a i=b i then 2 else 1)*overlapN I a b := by
  have hn := (List.nodup_cons.mp hd).1
  have f (u : Fin 3) :
      weight I (fun x => hitOn (i::I) a (put x i u)*hitOn (i::I) b (put x i u)) =
        (if a i=u ∨ b i=u then 0 else 1)*overlapN I a b := by
    unfold overlapN
    rw [←wt_scale]
    apply congrArg (weight I); funext x
    simp only [hitOn,show put x i u i = u from ite_eq_left rfl,hit_put hn]
    split <;> split <;> simp_all
  unfold overlapN
  rw [wt_cons _ _ hn]
  have val : ∀ u v : Fin 3, sum3 (fun t => if u=t ∨ v=t then 0 else 1) =
      if u=v then 2 else 1 := by decide
  simp only [sum3,f,←Nat.add_mul]
  simp only [sum3] at val
  rw [val]; rfl

theorem ov_pos (hd : I.Nodup) (a b : W) : 1 ≤ overlapN I a b := by
  induction I with
  | nil => exact Nat.le_refl _
  | cons i I ih =>
    rw [ov_cons hd]; have := ih (List.nodup_cons.mp hd).2; split <;> omega

theorem ov_self (hd : I.Nodup) (a : W) : overlapN I a a = 2^I.length := by
  unfold overlapN
  rw [←wt_hit I hd a]; apply congrArg (weight I); funext x
  rcases hit_bit I a x with e|e <;> simp [e]

theorem identity (hd : I.Nodup) (L : Fam) (cap : ∀ x, freq I L x ≤ 2) :
    single I L + total L (fun a => total L (overlapN I a)) = 2*(2^I.length*L.length) := by
  have sum : weight I (fun x => freq I L x * freq I L x) =
      total L (fun a => total L (overlapN I a)) := by
    have he (x : W) : freq I L x * freq I L x =
        total L (fun a => total L (fun b => hitOn I a x * hitOn I b x)) := by
      simp only [total_scale,Nat.mul_comm _ (total L _),freq]
    simp only [he,wt_total I L (fun x a => total L (fun b => hitOn I a x * hitOn I b x)),
      wt_total I L (fun x b => hitOn I _ x * hitOn I b x)]
    rfl
  rw [←sum,single,←wt_add,←wt_freq I hd L,←wt_scale]
  apply congrArg (weight I); funext x
  have := cap x
  rcases (show freq I L x = 0 ∨ freq I L x = 1 ∨ freq I L x = 2 by omega) with e|e|e <;> simp [e]

private theorem total_ov (hd : I.Nodup) (L : Fam) :
    2^I.length*L.length + L.length*(L.length-1) ≤ total L (fun a => total L (overlapN I a)) := by
  induction L with
  | nil => simp
  | cons a l ih =>
    have p : l.length ≤ total l (overlapN I a) := by
      simpa only [total_const,Nat.one_mul] using
        total_le l (fun _ => 1) (overlapN I a) (fun b _ => ov_pos hd a b)
    have q : l.length ≤ total l (fun b => overlapN I b a) := by
      simpa only [total_const,Nat.one_mul] using
        total_le l (fun _ => 1) (fun b => overlapN I b a) (fun b _ => ov_pos hd b a)
    have e : l.length*(l.length-1)+l.length=l.length*l.length := by
      by_cases z : l.length=0
      · simp [z]
      · rw [←Nat.mul_succ, show (l.length - 1).succ = l.length by omega]
    simp only [total_cons,ov_self hd,total_plus,List.length_cons,Nat.add_sub_cancel,
      Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega

theorem line_cap (h : Valid I L) (hd : I.Nodup) (hi : i ∈ I) (v : Fin 3) :
    line I L i + size L i v * (size L i v - 1) ≤ 2^(I.length-1)*size L i v ∧
    (size L i v = 1 → line I L i = 2^(I.length-1)) := by
  have hc (x) : freq (I.erase i) (part L i v) x ≤ 2 := by
    have hp := size_cap h hd hi x
    dsimp only at hp
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega
  have e := identity (hd.erase _) _ hc
  have u := total_ov (hd.erase i) (part L i v)
  rw [line_value h hd hi,List.length_erase_of_mem hi] at e
  rw [List.length_erase_of_mem hi] at u
  unfold size
  refine ⟨by omega,?_⟩
  cases z : part L i v with
  | nil => simp
  | cons b l =>
    intro hl
    have hz : l=[] := by simpa using hl
    rw [z,hz] at e
    simp only [total_cons,total_nil,ov_self (hd.erase i),List.length_erase_of_mem hi] at e
    simp at e
    omega

end Ternary.FiberPair
