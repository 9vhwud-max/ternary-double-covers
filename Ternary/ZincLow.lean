import Ternary.ZincExit

/-! A small kernel enumeration on ten nonnegative counts. It gives
the local consequences needed from the equality cases of the price. -/
namespace Ternary.Zinc
open Lower Chart Joint Wren Yarrow
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096

def other (a i j p k q s l r t : Nat) : Bool :=
  decide ((a=0 → i ≠ 1 ∧ j ≠ 1) ∧
    (i=0 → j=0 → p=3 → (3 ≤ k+q ∨ 3 ≤ k+s ∨ 3 ≤ l+r ∨ 3 ≤ l+t) ∧
      (a=0 → 9 ≤ k+l+2*(q+r+s+t))))

def filter (a i j k l p q r s t u : Nat) :=
  Xylem.spare a i j p k q l r &&
  Xylem.spare a j i p k s l t &&
  Xylem.spare a k i q j s l u &&
  Xylem.spare a l i r j t k u &&
  other a i j p k q s l r t &&
  other a i k q j p s l r u &&
  other a i l r j p t k q u &&
  other a j k s i p q l t u &&
  other a j l t i p r k s u &&
  other a k l u i q r j s t

variable {A : List (Box 4)} {i j k l : Fin 4}

theorem frame_intro (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) : Joint.Frame i j k l := by
  have cover : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d →
      b ≠ c → b ≠ d → c ≠ d → ∀ t, t=a ∨ t=b ∨ t=c ∨ t=d := by decide +kernel
  exact ⟨ij,ik,il,jk,jl,kl,cover i j k l ij ik il jk jl kl⟩

private theorem one (h : Double A) (f : Joint.Frame i j k l) :
    Xylem.spare (C A 0) (Xi A i) (Xi A j) (Xij A i j)
      (Xi A k) (Xij A i k) (Xi A l) (Xij A i l) = true := by
  have b := row_price h i
  rw [four_sum f] at b
  obtain ⟨ij,ik,il,_⟩ := f
  simp only [tariff,ij,ik,il,ite_true,ite_false] at b
  unfold Xylem.spare
  exact decide_eq_true (by omega)

private theorem forced (h : Double A) (ha : C A 0 = 0) (f : Joint.Frame i j k l)
    (hi : Xi A i = 0) (low : Xi A k+Xi A l+2*(Xij A i k+Xij A i l)<9) :
    ∃ v, 3 ≤ Y A i j v := by
  apply Classical.byContradiction
  intro hn
  have pay (v) : 3 ≤ Y A i k v + Y A i l v := by
    have hy := odd_row h ha i hi v
    rw [four_sum f,diag] at hy
    have := Y_ne_one h ha i hi j v
    have := Y_ne_one h ha i hi k v
    have := Y_ne_one h ha i hi l v
    have n : ¬3 ≤ Y A i j v := fun e => hn ⟨v,e⟩
    omega
  have a := Y_sum A i k f.2.1
  have b := Y_sum A i l f.2.2.1
  simp only [sum3] at a b
  have := pay 0
  have := pay 1
  have := pay 2
  omega

private theorem two (h : Double A) (ha : C A 0 ≤ 2) (f : Joint.Frame i j k l) :
    other (C A 0) (Xi A i) (Xi A j) (Xij A i j) (Xi A k) (Xij A i k) (Xij A j k)
      (Xi A l) (Xij A i l) (Xij A j l) = true := by
  unfold other
  apply decide_eq_true
  refine ⟨fun z => ⟨Xi_no_one h z i,Xi_no_one h z j⟩,?_⟩
  intro x y p
  constructor
  · obtain ⟨t,it,jt,hit⟩ := alternative h ha f.1 x y p
    rcases f.2.2.2.2.2.2 t with rfl | rfl | rfl | rfl <;> grind
  intro z
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨v,hv⟩ := forced h z f x (by omega)
  have ff : Joint.Frame j i k l := by
      obtain ⟨ij,ik,il,jk,jl,kl,_⟩ := f
      exact frame_intro (Ne.symm ij) jk jl ik il kl
  obtain ⟨w,hw⟩ := forced h z ff y (by omega)
  have hv0 : C (restrictList A i v) 0 = 0 := by have := one_cut A i v; omega
  have := reverse_three h f.1 x y hv0 hv hw
  omega

theorem allowed (h : Double A) (ha : C A 0 ≤ 2) (f : Joint.Frame i j k l) :
    filter (C A 0) (Xi A i) (Xi A j) (Xi A k) (Xi A l)
      (Xij A i j) (Xij A i k) (Xij A i l) (Xij A j k) (Xij A j l) (Xij A k l) = true := by
  unfold filter
  have h0 := one h (show Joint.Frame i j k l from f)
  have h1 := one h (show Joint.Frame j i k l from by
      obtain ⟨ij,ik,il,jk,jl,kl,_⟩ := f
      exact frame_intro (Ne.symm ij) jk jl ik il kl)
  have h2 := one h (show Joint.Frame k i j l from by
      obtain ⟨ij,ik,il,jk,jl,kl,_⟩ := f
      exact frame_intro (Ne.symm ik) (Ne.symm jk) kl ij il jl)
  have h3 := one h (show Joint.Frame l i j k from by
      obtain ⟨ij,ik,il,jk,jl,kl,_⟩ := f
      exact frame_intro (Ne.symm il) (Ne.symm jl) (Ne.symm kl) ij ik jk)
  have h4 := two h ha (show Joint.Frame i j k l from f)
  have h5 := two h ha (show Joint.Frame i k j l from by
      obtain ⟨ij,ik,il,jk,jl,kl,_⟩ := f
      exact frame_intro ik ij il (Ne.symm jk) kl jl)
  have h6 := two h ha (show Joint.Frame i l j k from by
      obtain ⟨ij,ik,il,jk,jl,kl,_⟩ := f
      exact frame_intro il ij ik (Ne.symm jl) (Ne.symm kl) jk)
  have h7 := two h ha (show Joint.Frame j k i l from by
      obtain ⟨ij,ik,il,jk,jl,kl,_⟩ := f
      exact frame_intro jk (Ne.symm ij) jl (Ne.symm ik) kl il)
  have h8 := two h ha (show Joint.Frame j l i k from by
      obtain ⟨ij,ik,il,jk,jl,kl,_⟩ := f
      exact frame_intro jl (Ne.symm ij) jk (Ne.symm il) (Ne.symm kl) ik)
  have h9 := two h ha (show Joint.Frame k l i j from by
      obtain ⟨ij,ik,il,jk,jl,kl,_⟩ := f
      exact frame_intro kl (Ne.symm ik) (Ne.symm jk) (Ne.symm il) (Ne.symm jl) ij)
  simp only [Xij_symm A j i,Xij_symm A k i,Xij_symm A l i,
    Xij_symm A k j,Xij_symm A l j,Xij_symm A l k] at *
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  rfl

def conclusion (a i j p q r : Nat) : Prop :=
  (a=2 → i=0 ∧ p+q+r=4) ∧
  (a=0 → (i=0 ∨ i=2 ∨ i=3) ∧ p%2=0 ∧ (i=3 → p=0) ∧ (i=2 → j=3 → q=r))

instance (a i j p q r : Nat) : Decidable (conclusion a i j p q r) := by
  unfold conclusion
  infer_instance

def check (a b c : Nat) :=
  Xylem.over b b b b b fun i j k l =>
  decide (a=0 ∧ (i=1 ∨ j=1 ∨ k=1 ∨ l=1)) ||
  upto (fun p =>
  upto (fun q =>
  upto (fun r =>
  decide (conclusion a i j p q r) || !Xylem.spare a i j p k q l r ||
  upto (fun s =>
  upto (fun t =>
    !filter a i j k l p q r s t (c-p-q-r-s-t))
    (c-p-q-r-s)) (c-p-q-r)) (c-p-q)) (c-p)) c

private theorem lift_check {a b c i j k l p q r s t u : Nat} (ok : check a b c = true)
    (b1 : i+j+k+l=b) (c1 : p+q+r+s+t+u=c)
    (f : filter a i j k l p q r s t u = true) : conclusion a i j p q r := by
  have f' := f
  simp only [filter,Bool.and_eq_true] at f'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨pay,_⟩,_⟩,_⟩,ij⟩,_⟩,_⟩,_⟩,_⟩,kl⟩ := f'
  simp only [other,decide_eq_true_eq] at ij kl
  have g : ¬(a=0 ∧ (i=1 ∨ j=1 ∨ k=1 ∨ l=1)) := by grind
  unfold check at ok
  have v := Xylem.over_use ok b1 (by omega) (by omega) (by omega) (by omega)
  rw [decide_eq_false g,Bool.false_or] at v
  have v := upto_use (v:=p) v (by omega)
  have v := upto_use (v:=q) v (by omega)
  have v := upto_use (v:=r) v (by omega)
  by_cases e : conclusion a i j p q r
  · exact e
  rw [decide_eq_false e,pay] at v
  simp only [Bool.not_true,Bool.false_or] at v
  have v := upto_use (v:=s) v (by omega)
  have v := upto_use (v:=t) v (by omega)
  rw [show c-p-q-r-s-t = u by omega,f] at v
  contradiction

set_option maxHeartbeats 18000000 in
private theorem small {a b c : Nat} (size :
    (a=2 ∧ ((b=0 ∧ c=8) ∨ (b=2 ∧ c=5) ∨ (b=4 ∧ c=2))) ∨
    (a=0 ∧ b=5 ∧ c=4)) : check a b c = true := by
  rcases size with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ | ⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem pattern (h : Double A) (f : Joint.Frame i j k l)
    (tight : 7*C A 0+6*C A 1+4*C A 2 = 46)
    (profile : C A 0 = 2 ∨ (C A 0 = 0 ∧ C A 1 = 5)) :
    conclusion (C A 0) (Xi A i) (Xi A j) (Xij A i j) (Xij A i k) (Xij A i l) := by
  have b := sum_Xi A
  rw [four_sum f] at b
  apply lift_check (small (a:=C A 0) ?_) b (edge_sum f A).symm (allowed h (by omega) f)
  rcases profile with p|⟨p,q⟩
  · have a : C A 1=0 ∨ C A 1=2 ∨ C A 1=4 := by omega
    rcases a with e|e|e <;> omega
  · omega

end Ternary.Zinc
