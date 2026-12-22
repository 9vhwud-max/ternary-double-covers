import Ternary.DawnDimBase

/-! Strict growth under tensoring by a nonconstant side in a linked system. -/
namespace Ternary.DawnDim
open Lower Chart
open scoped Classical
set_option maxHeartbeats 1200000

variable {α β : Type} {L I : List α} {F : α → β → Nat}

private theorem separator {s t : Side} (h : s ≠ t) :
    (∃ i, s.hit i = 0 ∧ t.hit i = 1) ∨
    (∃ i j, s.hit i = s.hit j ∧ t.hit i = 1 ∧ t.hit j = 0) := by
  cases s with
  | one a | omitOne a =>
    cases t with
    | one b | omitOne b => revert h b a;decide

/-- A representation over a suffix-independent list can only
use terms having the target's new side. -/
theorem pure (h : Indep I F) (s : α → Side) {a : α} {p : α → Nat}
    (e : ∀ x, comb I (join s F) p x % 2 = join s F a x % 2)
    {b : α} (m : b ∈ I) (ne : s a ≠ s b) : p b % 2 = 0 := by
  let u (i : Fin 3) (b : α) := p b * (s b).hit i
  have eq (i : Fin 3) (x : β) : comb I F (u i) x % 2 = (s a).hit i*F a x%2 := by
    rw [show comb I F (u i) x = comb I (join s F) p (i,x) from (project s F p I i x).symm]
    exact e _
  rcases separator ne with ⟨i,ia,ib⟩ | ⟨i,j,ia,ib,jb⟩
  · have v := h (u i) (fun x => by rw [eq,ia,Nat.zero_mul]) b m
    simpa [u,ib] using v
  have g (x : β) : comb I F (fun c => u i c + u j c) x % 2 = 0 := by
    have y : comb I F (fun c => u i c + u j c) x = comb I F (u i) x + comb I F (u j) x := by
      simp only [comb,Nat.add_mul,total_plus]
    have z := eq i x
    rw [ia,←eq] at z
    rw [y];omega
  simpa [u,ib,jb] using h _ g b m

private theorem noMix (k : Indep I F) (s : α → Side) (p : α → α → Nat)
    (e : ∀ a ∈ L, ∀ x, comb I (join s F) (p a) x % 2 = join s F a x % 2)
    (u : α → Nat) (h : ∀ x, comb L (join s F) u x % 2 = 0)
    (r : Side) (x : Fin 3 × β) :
    comb L (join s F) (fun a => if decide (s a = r) then u a else 0) x % 2 = 0 := by
  have z := joinIndep s k (fun b => total L (fun a => u a * p a b))
    (fun y => (expand p e u y).symm.trans (h y))
  rw [expand p e]
  unfold comb
  apply modzero
  intro b m
  suffices total L (fun a => (if decide (s a = r) then u a else 0) * p a b) % 2 = 0 by
    simpa using liftMod (b:=0) this (join s F b x)
  by_cases g : s b = r
  · apply Eq.trans _ (z b m)
    apply modsum
    intro a ma
    by_cases f : s a = r
    · simp [f]
    have h₀ := pure k s (e a ma) m (fun q => f (q.trans g))
    simp [f,Nat.mul_mod (u a) (p a b) 2,h₀]
  apply modzero
  intro a ma
  by_cases f : s a = r
  · have h₀ := pure k s (e a ma) m (fun q => g (q.symm.trans f))
    simp [f,Nat.mul_mod (u a) (p a b) 2,h₀]
  simp [f]

def Varies (L : List α) (s : α → Side) := ∃ a ∈ L, ∃ c ∈ L, s a ≠ s c

theorem escapes (k : Indep I F) (s : α → Side) (link : Linked L (join s F))
    (v : Varies L s) : ∃ a ∈ L, ¬Spans I (join s F) a := by
  apply Classical.byContradiction;intro no
  have all (a : α) : ∃ p, a ∈ L → ∀ x, comb I (join s F) p x % 2 = join s F a x % 2 := by
    by_cases g : a ∈ L
    · have sp : Spans I (join s F) a := Classical.byContradiction fun e => no ⟨a,g,e⟩
      obtain ⟨p,hp⟩ := sp;exact ⟨p,fun _ => hp⟩
    exact ⟨fun _ => 0,fun m => False.elim (g m)⟩
  obtain ⟨a,ma,c,mc,ne⟩ := v
  obtain ⟨u,h,x,w⟩ := link (fun b => decide (s b = s a)) ⟨a,ma,by simp⟩
    ⟨c,mc,by simp [Ne.symm ne]⟩
  exact w (noMix k s (fun b => Classical.choose (all b))
    (fun b => Classical.choose_spec (all b)) _ h (s a) x)

theorem gain {J : List α} (s : α → Side)
    (link : Linked L (join s F)) (v : Varies L s)
    (k : Indep I F) (nd : I.Nodup) (e : L.Perm (I++J)) :
    ∃ a : α, ∃ K : List α, L.Perm ((a::I)++K) ∧
      (a::I).Nodup ∧ Indep (a::I) (join s F) := by
  obtain ⟨a,m,n⟩ := escapes k s link v
  have out : a ∉ I := fun y => n (inSpan _ nd y)
  have mj := (List.mem_append.mp (e.mem_iff.mp m)).resolve_left out
  obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp mj
  refine ⟨a,A++B,?_,List.nodup_cons.mpr ⟨out,nd⟩,independenceStep (joinIndep s k) n⟩
  exact e.trans (((List.perm_middle (a:=a) (l₁:=A) (l₂:=B)).append_left I).trans
    (List.perm_middle (a:=a) (l₁:=I) (l₂:=A++B)))

end Ternary.DawnDim
