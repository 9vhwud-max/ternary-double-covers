import Ternary.CometCore

/-! Binary column independence, over lists. Relations can be
expressed by natural weights, reduced modulo two at evaluation. -/
namespace Ternary.DawnDim
open Lower Chart
open scoped Classical
set_option maxHeartbeats 1000000

variable {α β : Type} {L I : List α} {F : α → β → Nat}

def comb (I : List α) (F : α → β → Nat) (u : α → Nat) (x : β) :=
  total I (fun b => u b * F b x)

def Indep (I : List α) (F : α → β → Nat) :=
  ∀ u, (∀ x, comb I F u x % 2 = 0) → ∀ b ∈ I, u b % 2 = 0

def Spans (I : List α) (F : α → β → Nat) (a : α) :=
  ∃ p, ∀ x, comb I F p x % 2 = F a x % 2

/-- Every nontrivial colouring cuts across some dependency. -/
def Linked (L : List α) (F : α → β → Nat) :=
  ∀ y : α → Bool, (∃ a ∈ L, y a = true) → (∃ c ∈ L, y c = false) →
    ∃ u, (∀ x, comb L F u x % 2 = 0) ∧
      ∃ x, comb L F (fun b => if y b then u b else 0) x % 2 ≠ 0

theorem modsum (I : List α) {f g : α → Nat} (h : ∀ a ∈ I, f a % 2 = g a % 2) :
    total I f % 2 = total I g % 2 := by
  induction I with
  | nil => rfl
  | cons a I ih =>
    have p := h a (by simp)
    have q := ih fun b m => h b (by simp [m])
    rw [total_cons,total_cons];omega

theorem modzero (I : List α) {f : α → Nat} (h : ∀ a ∈ I, f a % 2 = 0) :
    total I f % 2 = 0 := by
  have z := modsum I (g:=fun _ => 0) h
  simpa only [total_const,Nat.zero_mul,Nat.zero_mod] using z

theorem commute (I : List α) (J : List β) (f : α → β → Nat) :
    total I (fun b => total J (f b)) = total J (fun c => total I (fun b => f b c)) := by
  induction I with
  | nil => simp [total_const]
  | cons a I ih => simp only [total_cons,total_plus,ih]

theorem liftMod {a b : Nat} (h : a % 2 = b % 2) (c : Nat) :
    a*c % 2 = b*c % 2 := by
  rw [Nat.mul_mod,Nat.mul_mod b,h]

theorem changeWeights {u v : α → Nat} (x : β) (w : ∀ a ∈ I, u a % 2 = v a % 2) :
    comb I F u x % 2 = comb I F v x % 2 :=
  modsum I fun a m => liftMod (w a m) _

theorem independenceStep (h : Indep I F) {a : α} (n : ¬ Spans I F a) :
    Indep (a::I) F := by
  intro u hu
  have s (x : β) : (u a*F a x + comb I F u x) % 2 = 0 := by
    simpa [comb] using hu x
  by_cases z : u a % 2 = 0
  · have e (x : β) : comb I F u x % 2 = 0 := by
      have q := liftMod (b:=0) z (F a x)
      have := s x
      rw [Nat.zero_mul] at q;omega
    intro b m
    rcases List.mem_cons.mp m with e'|m
    · rw [e'];exact z
    exact h _ e b m
  exfalso
  apply n
  refine ⟨u,fun x => ?_⟩
  have q := liftMod (show u a % 2 = 1%2 by omega) (F a x)
  have := s x
  rw [Nat.one_mul] at q;omega

theorem inSpan (F : α → β → Nat) (nd : I.Nodup) {a : α} (m : a ∈ I) : Spans I F a := by
  refine ⟨fun b => if a = b then 1 else 0,fun x => ?_⟩
  induction I with
  | nil => contradiction
  | cons b I ih =>
    obtain ⟨out,ni⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with e|m
    · subst b
      have z : total I (fun b => (if a = b then 1 else 0) * F b x) % 2 = 0 := by
        apply modzero
        intro b mb
        have h : a ≠ b := fun e => out (e.symm ▸ mb)
        simp [h]
      unfold comb
      simp only [total_cons,ite_true,Nat.one_mul];omega
    have ne : a ≠ b := fun e => out (e ▸ m)
    unfold comb
    simp only [total_cons,ite_eq_right ne,Nat.zero_mul,Nat.zero_add]
    exact ih ni m

theorem expand (p : α → α → Nat) (hs : ∀ a ∈ L, ∀ x, comb I F (p a) x % 2 = F a x % 2)
    (u : α → Nat) (x : β) :
    comb L F u x % 2 =
      comb I F (fun b => total L (fun a => u a * p a b)) x % 2 := by
  have e : comb L F u x % 2 =
      total L (fun a => u a * comb I F (p a) x) % 2 := by
    apply modsum
    intro a m
    rw [Nat.mul_comm (u a),Nat.mul_comm (u a)]
    exact liftMod (hs a m x).symm _
  rw [e]
  have z (b : α) :
      total L (fun a => (u a * p a b) * F b x) =
        total L (fun a => u a * p a b) * F b x := by
    rw [Nat.mul_comm,←total_scale]
    congr 1;funext a;ac_rfl
  unfold comb
  simp only [←total_scale]
  rw [commute L I (fun a b => u a * (p a b * F b x))]
  simp only [←Nat.mul_assoc,z]

theorem sideSome (s : Side) : ∃ x, s.hit x = 1 := by
  cases s with
  | one i => exact ⟨i,by simp [Side.hit]⟩
  | omitOne i =>
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact ⟨1,by decide⟩
    · exact ⟨0,by decide⟩
    · exact ⟨0,by decide⟩

def join (s : α → Side) (F : α → β → Nat) (a : α) (t : Fin 3 × β) :=
  (s a).hit t.1 * F a t.2

theorem project (s : α → Side) (F : α → β → Nat) (u : α → Nat) (I : List α)
    (i : Fin 3) (x : β) :
    comb I (join s F) u (i,x) = comb I F (fun a => u a * (s a).hit i) x := by
  simp only [comb,join,Nat.mul_assoc]

theorem projectLinked (s : α → Side) (h : Linked L (join s F)) : Linked L F := by
  intro y p q
  obtain ⟨u,e,⟨i,x⟩,w⟩ := h y p q
  refine ⟨fun a => u a * (s a).hit i,?_,x,?_⟩
  · intro z;rw [←project];exact e _
  rw [project] at w
  have t (a : α) : (if y a then u a else 0) * (s a).hit i =
      (if y a then u a * (s a).hit i else 0) := by cases y a <;> simp
  rw [funext t] at w;exact w

theorem joinIndep (s : α → Side) (h : Indep I F) : Indep I (join s F) := by
  intro u p a m
  obtain ⟨i,e⟩ := sideSome (s a)
  have y := h (fun b => u b * (s b).hit i)
    (fun x => by rw [←project];exact p _) a m
  simpa only [e,Nat.mul_one] using y

end Ternary.DawnDim
