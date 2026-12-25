import Ternary.GodwitPulse

/-! Rigidity at six occurrences and a missing corner shared by two full projections. -/
namespace Ternary.Godwit
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

structure Rich (L : List (Box d)) (F : Box d → Nat) (i j k : Fin d)
    : Prop extends Sheet L F i j k where
  x : area L F i j=6
  y : area L F i k=6
  z : area L F j k=6

theorem Rich.swap (H : Rich L F i j k) : Rich L F j i k :=
  ⟨H.toSheet.swap,by rw [area_flip]; exact H.x,H.z,H.y⟩

theorem Rich.flip (H : Rich L F i j k) : Rich L F i k j :=
  ⟨H.toSheet.flip,H.y,H.x,by rw [area_flip]; exact H.z⟩

theorem Rich.roll (H : Rich L F i j k) : Rich L F j k i := H.swap.flip

theorem Rich.uniform (H : Rich L F i j k) (g : total L F=6) (v : Z) : freqAt L F i v=4 := by
  have h (w) := H.toSheet.both (v:=w) (by rw [H.toSheet.dense H.x]; decide)
    (by rw [H.flip.toSheet.dense H.y]; decide)
  obtain ⟨a,b,r,s,t⟩ := other v
  have := h v; have := h a; have := h b
  have u := mass_at L F i 1 H.a
  rw [perm3 _ r s t,g] at u; omega

theorem Rich.avoid (H : Rich L F i j k) (g : total L F=6)
    (p : face L F i j v w%2=0) (hb : b ∈ L) (e : F b ≠ 0)
    (m : touch b i v=0) (n : touch b j w=0) : False := by
  have lo := face_low L F i j v w
  have hf := H.uniform g v; have hg := H.swap.uniform g w
  have x : face L F i j v w ≤ 2 := by
    have r := H.toSheet.dense H.x v
    have s := face_sum L F i j v 1 H.b
    obtain ⟨a,c,u,t,d⟩ := other w
    unfold dots2 at r
    rw [perm3 _ u t d] at r s
    have := H.toSheet.odd (v:=v) (w:=a)
    have := H.toSheet.odd (v:=v) (w:=c)
    omega
  have z : freqAt L F i v+freqAt L F j w=total L F+face L F i j v w := by omega
  unfold freqAt face at z
  rw [← total_plus,← total_plus] at z
  have f := flawless (fun a _ => by
    rcases hit_bit a i v with y|y <;> rcases hit_bit a j w with l|l <;>
      simp only [y,l,Nat.mul_zero,Nat.mul_one] <;> omega) z hb
  simp [m,n] at f
  exact e f.symm

variable {P : Box d → Nat}

def EqPanel (L : List (Box d)) (F G P : Box d → Nat) (i j : Fin d) :=
  ∀ v w, (face L F i j v w + face L G i j v w + face L P i j v w)%2=0

theorem EqPanel.swap (p : EqPanel L F G P i j) : EqPanel L F G P j i := by
  intro w v; rw [face_flip,face_flip L G,face_flip L P]; exact p v w

theorem missing_corner (H : FiveWay L F i j k) (U : Rich L G i j k)
    (V : Rich L P i j k) (p : EqPanel L F G P i j)
    (a : dots2 L F i j v = 0) (c : dots2 L F j i w = 0) :
    face L G i j v w%2=0 := by
  have z : ∀ x, face L F i j x w%2=0 := by
    intro x
    have t : face L F j i w x%2≤dots2 L F j i w := sum3ge (fun y => face L F j i w y%2) x
    rw [face_flip]; omega
  have r (x) (h : dots2 L F i j x=2) : face L G i j x w%2=1 := by
    obtain ⟨b,d,u,t,m⟩ := other w
    have e := U.toSheet.dense U.x x
    have g := V.toSheet.dense V.x x
    unfold dots2 at h e g
    rw [perm3 _ u t m] at h e g
    have := p x w; have := p x b; have := p x d; have := z x
    omega
  obtain ⟨b,d,u,t,m⟩ := other v
  have f := H.four
  unfold area at f; rw [perm3 _ u t m] at f
  have := H.b.two L i b; have := H.b.two L i d
  have e := r b (by omega); have g := r d (by omega)
  have q := U.swap.toSheet.dense U.swap.x w
  unfold dots2 at q; rw [perm3 _ u t m] at q
  simp only [face_flip L G j i] at q
  omega

end Ternary.Godwit
