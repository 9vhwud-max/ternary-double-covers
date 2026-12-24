import Ternary.SkylarkCuts

/-! A five-occurrence loose triple has a two-occurrence slice on at least two axes. -/
namespace Ternary.Harrier
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

variable {f : Fin d → Fin d}


def packet (L : List (Box d)) (i j k : Fin d) :=
  freqAt L (cube i j k) i

theorem packet_sum (L : List (Box d)) (i j k : Fin d) :
    sum3 (packet L i j k) = 2*count L i j k :=
  mass_at L _ i 1 (fun _ => cube_first)

theorem packet_range (H : Hub L s o) (F : Five L i j k) (v : Z) :
    2 ≤ packet L i j k v ∧ packet L i j k v ≤ 4 := by
  have p (u) : 1 ≤ absent L (cube i j k) i u := by
    rw [cube12]; exact F.1.swap.spread H F.2.2.2.1 u
  obtain ⟨y,z,yv,zv,yz⟩ := other v
  have q := absent_sum L (cube i j k) i (fun _ => cube_first)
  rw [perm3 _ yv zv yz] at q
  have e : total L (cube i j k) = 5 := F.2.1
  have := p v; have := p y; have := p z
  have := split_total L (cube i j k) i v
  unfold packet; omega

theorem full_row (H : Hub L s o) (F : Five L i j k)
    (p : ∀ u, 3 ≤ packet L k j i u)
    (a : face L (cube i j k) i k v w % 2 = 1) : 4 ≤ packet L i j k v := by
  have e : total L (cube i j k) = 5 := F.2.1
  have m : sum3 (face L (cube i j k) i k v) % 2 = 0 := by
    rw [face_sum L _ _ _ _ 1 (fun _ => cube_third)]; omega
  obtain ⟨x,xw,t⟩ := two_odd _ m w a
  have lo : 3 ≤ absent L (cube i j k) k w + absent L (cube i j k) k x := by
    obtain ⟨y,z,hy,hz,ne⟩ := other w
    have h : ∃ b : Z, b≠w ∧ x≠b := by
      by_cases q : x=y
      · exact ⟨z,hz,by rw [q]; exact ne⟩
      exact ⟨y,hy,q⟩
    obtain ⟨r,yw,xy⟩ := h
    have f := absent_sum L (cube i j k) k (fun _ => cube_third)
    rw [perm3 _ xw yw xy] at f
    have s := p r
    unfold packet at s; rw [cube13 k j i] at s
    have := split_total L (cube i j k) k r
    omega
  have := F.1.odd_heavy H v w a
  have := F.1.odd_heavy H v x t
  have := joint_gap L i j k v w x xw
  unfold packet; omega

theorem thin (H : Hub L s o) (F : Five L i j k)
    (p : ∀ u, 3 ≤ packet L k j i u) : ∃ v, packet L i j k v = 2 := by
  obtain ⟨x,y,r⟩ := F.2.2.1
  let D (v : Z) := face L (cube i j k) i k v y
  have m : sum3 D % 2 = 0 := by
    have t : D = face L (cube i j k) k i y := funext fun v => face_flip ..
    rw [t,face_sum L _ _ _ _ 1 (fun _ => cube_first)]; omega
  obtain ⟨z,zx,a⟩ := two_odd D m x r
  have b := full_row H F p r
  have c := full_row H F p (v:=z) (w:=y) a
  obtain ⟨g,h,hg,hh,n⟩ := other x
  have q := packet_sum L i j k
  rw [F.2.1,perm3 _ hg hh n] at q
  have := packet_range H F g
  have := packet_range H F h
  have e : z=g ∨ z=h :=
    (by decide : ∀ x g h z : Z, g ≠ x → h ≠ x → g ≠ h → z ≠ x → z=g ∨ z=h) x g h z hg hh n zx
  rcases e with rfl|rfl
  · exact ⟨h,by omega⟩
  · exact ⟨g,by omega⟩

end Ternary.Harrier
