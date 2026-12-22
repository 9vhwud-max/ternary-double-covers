import Ternary.DawnDimPlane
import Ternary.DawnDim

namespace Ternary.DawnDim
open Lower Chart CometCore
open scoped Classical
set_option maxHeartbeats 1500000
variable {α β : Type} {L I : List α} {F : α → β → Nat}

private theorem noCross (k : Indep I F) (p : α → α → Nat)
    (e : ∀ a ∈ L, ∀ x, comb I F (p a) x % 2 = F a x % 2)
    (link : Linked L F) (y : α → Bool)
    (yes : ∃ c ∈ L, y c = true) (no : ∃ c ∈ L, y c = false)
    (same : ∀ a ∈ L, ∀ b ∈ I, p a b % 2 = 1 → y a = y b) : False := by
  obtain ⟨u,h,x,w⟩ := link y yes no
  apply w
  have z := k (fun b => total L (fun a => u a * p a b))
    (fun j => (expand p e u j).symm.trans (h j))
  rw [expand p e]
  unfold comb
  apply modzero
  intro b m
  suffices total L (fun a => (if y a then u a else 0) * p a b) % 2 = 0 by
    simpa using liftMod (b:=0) this (F b x)
  have r : total L (fun a => (if y a then u a else 0) * p a b) % 2 =
      total L (fun a => (if y b then u a else 0) * p a b) % 2 := by
    apply modsum
    intro a ma
    by_cases t : p a b%2=1
    · rw [same a ma b m t]
    have q : p a b%2=0 := by omega
    rw [Nat.mul_mod,Nat.mul_mod _ (p a b),q];simp
  rw [r]
  cases y b with
  | true => simpa using z b m
  | false => simp [total_const]

private theorem chooseSpan (g : ∀ a ∈ L, Spans I F a) :
    ∃ p : α → α → Nat, ∀ a ∈ L, ∀ x, comb I F (p a) x % 2 = F a x % 2 := by
  have e (a : α) : ∃ p, a ∈ L → ∀ x, comb I F p x % 2 = F a x % 2 := by
    by_cases h : a ∈ L
    · obtain ⟨p,t⟩ := g a h;exact ⟨p,fun _ => t⟩
    exact ⟨fun _ => 0,fun m => False.elim (h m)⟩
  exact ⟨fun a => Classical.choose (e a),fun a => Classical.choose_spec (e a)⟩

private theorem other {s : α → Side} {a : α} {q : α → Nat}
    (g : ∀ x, comb I F q x % 2 = F a x % 2) (out : ¬Spans I (join s F) a) :
    ∃ b ∈ I, s a ≠ s b ∧ q b%2=1 := by
  apply Classical.byContradiction;intro no
  apply out;refine ⟨q,?_⟩
  rintro ⟨i,x⟩
  have e := liftMod (g x) ((s a).hit i)
  rw [Nat.mul_comm,Nat.mul_comm (F a x)] at e
  apply Eq.trans _ e
  unfold comb
  rw [←total_scale]
  apply modsum
  intro b m
  simp only [join]
  by_cases h : s a = s b
  · rw [h];congr 1;ac_rfl
  have z : q b%2=0 := by
    have j : q b%2 ≠ 1 := fun t => no ⟨b,m,h,t⟩
    omega
  rw [Nat.mul_left_comm ((s a).hit i) (q b)]
  rw [Nat.mul_mod (q b),Nat.mul_mod (q b),z];simp

private theorem second (k : Indep I F) {s : α → Side} (w : Wide L s)
    (link : Linked L (join s F)) (sub : ∀ b ∈ I, b ∈ L)
    (g : ∀ a ∈ L, Spans I F a) {a : α} (ma : a ∈ L) (out : ¬Spans I (join s F) a) :
    ∃ c ∈ L, ¬Spans (a::I) (join s F) c := by
  apply Classical.byContradiction;intro no
  have g' (c) (m : c ∈ L) : Spans (a::I) (join s F) c :=
    Classical.byContradiction fun h => no ⟨c,m,h⟩
  obtain ⟨q,e⟩ := chooseSpan g
  obtain ⟨p,f⟩ := chooseSpan g'
  obtain ⟨b,mb,ne,z⟩ := other (e a ma) out
  have h (c) (mc : c ∈ L) (pc : p c a%2=1) :
      s c = s a ∨ ∀ i, ((s a).hit i + (s b).hit i)%2 = (s c).hit i := by
    apply carry (p:=p c b) (q:=q c b) ne
    intro i
    have t := coefficients k s q e ma mc (f c mc) mb i
    have l : (p c a*q a b)%2=1 := by rw [Nat.mul_mod,pc,z]
    have r := liftMod (b:=1) l ((s a).hit i)
    rw [Nat.one_mul] at r;omega
  obtain ⟨d,md,ny⟩ := w a ma b (sub b mb) ne
  apply noCross (independenceStep (joinIndep s k) out) p f link
    (fun c => decide (OnLine (s a) (s b) (s c))) ⟨a,ma,by simp [OnLine]⟩ ⟨d,md,by simp [ny]⟩
  intro c mc v mv pv
  have hh := h c mc
  rcases List.mem_cons.mp mv with rfl|m
  · have t : OnLine (s v) (s b) (s c) := (hh pv).elim Or.inl (fun r => .inr (.inr r))
    simp [t,show OnLine (s v) (s b) (s v) from Or.inl rfl]
  have eq (i) : (p c a*q a v*(s a).hit i + (s v).hit i)%2 =
      q c v*(s c).hit i%2 := by
    have t := coefficients k s q e ma mc (f c mc) m i
    have r := liftMod (b:=1) pv ((s v).hit i)
    rw [Nat.one_mul] at r;omega
  have r := propagates (b:=s b) eq (fun y => hh (by
    rw [Nat.mul_mod] at y
    rcases (show p c a % 2 = 0 ∨ p c a % 2 = 1 by omega) with j|j
    · rw [j,Nat.zero_mul] at y;contradiction
    exact j))
  simp [r]

private theorem insertCol {J : List α} (k : Indep I F) (nd : I.Nodup)
    (e : L.Perm (I++J)) (g : ∃ a ∈ L, ¬Spans I F a) :
    ∃ a : α, ∃ K : List α, L.Perm ((a::I)++K) ∧
      (a::I).Nodup ∧ Indep (a::I) F := by
  obtain ⟨a,m,n⟩ := g
  have out : a ∉ I := fun y => n (inSpan _ nd y)
  have mj := (List.mem_append.mp (e.mem_iff.mp m)).resolve_left out
  obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp mj
  refine ⟨a,A++B,?_,List.nodup_cons.mpr ⟨out,nd⟩,independenceStep k n⟩
  exact e.trans (((List.perm_middle (a:=a) (l₁:=A) (l₂:=B)).append_left I).trans
    (List.perm_middle (a:=a) (l₁:=I) (l₂:=A++B)))

theorem gainTwo {J : List α} (s : α → Side)
    (link : Linked L (join s F)) (v : Varies L s) (w : Wide L s)
    (k : Indep I F) (nd : I.Nodup) (e : L.Perm (I++J)) :
    ∃ K M : List α, L.Perm (K++M) ∧ K.Nodup ∧ Indep K (join s F) ∧ K.length = I.length+2 := by
  by_cases h : ∀ a ∈ L, Spans I F a
  · obtain ⟨a,m,n⟩ := escapes k s link v
    have sub (b) (mb : b ∈ I) := e.mem_iff.mpr (List.mem_append.mpr (.inl mb))
    have g := second k w link sub h m n
    have out : a ∉ I := fun y => n (inSpan _ nd y)
    have mj := (List.mem_append.mp (e.mem_iff.mp m)).resolve_left out
    obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp mj
    have z := e.trans (((List.perm_middle (a:=a) (l₁:=A) (l₂:=B)).append_left I).trans
      (List.perm_middle (a:=a) (l₁:=I) (l₂:=A++B)))
    obtain ⟨c,K,y,t,f⟩ := insertCol (independenceStep (joinIndep s k) n)
      (List.nodup_cons.mpr ⟨out,nd⟩) z g
    exact ⟨c::a::I,K,y,t,f,rfl⟩
  have g : ∃ a ∈ L, ¬ Spans I F a :=
    Classical.byContradiction fun no => h fun a m => Classical.byContradiction fun n => no ⟨a,m,n⟩
  obtain ⟨a,K,r,t,f⟩ := insertCol k nd e g
  obtain ⟨c,M,p,y,z⟩ := gain s link v f t r
  exact ⟨c::a::I,M,p,y,z,rfl⟩

end Ternary.DawnDim
