import Ternary.AukForce

/-! The two punctured layers and the orientation are forced. -/
namespace Ternary.Auk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


variable {p : Map2} {F : Map3} {x y z a b c i j : Ink}

theorem Plane.cross (h : Plane p) (e : area p=8) (m : miss p a b=1) :
    horiz p a + vert p b=5 := by
  have := h.valid a b; have := h.even
  have := h.near e a b
  have := h.bit a b; omega

theorem Plane.off (h : Plane p) (e : area p=8) (m : miss p a b=1)
    (ia : i≠a) (jb : j≠b) : p i j=1 := by
  have := h.bit i j
  by_cases he : p i j=0
  · have v := h.another e he b (Ne.symm jb)
    have q : horiz p i ≤ p i j+2*1 := upper3 _ (h.bit i) j
    obtain ⟨u,ui,ua⟩ := last_ink ia
    have ha : area p=horiz p a+horiz p i+horiz p u := shuffled _ ia ua (Ne.symm ui)
    have := h.cross e m
    have := h.smallH u
    omega
  omega

theorem Book.parallel (h : Book F) {t : Ink} (ne : c≠z) (nt : t≠c)
    (hz : area (pageZ F z)=8 ∧ miss (pageZ F z) a b=1)
    (ht : area (pageZ F t)=8 ∧ miss (pageZ F t) a b=1)
    (ha : ∀ j, F a j c=0) (hb : ∀ i, F i b c=0) :
    pageZ F t = pageZ F z := by
  by_cases e : t=z
  · rw [e]
  funext i j
  by_cases q : i=a ∨ j=b
  · have h0 : F i j c=0 := by
      rcases q with rfl|rfl
      · exact ha j
      exact hb i
    have h1 := (h.side i).hor j z
    have h2 := (h.side i).hor j t
    unfold horiz pageX at h1 h2
    rw [shuffled _ ne e (Ne.symm nt)] at h1 h2
    unfold pageZ
    omega
  have hi : i≠a := fun he => q (.inl he)
  have hj : j≠b := fun he => q (.inr he)
  rw [(h.top t).off ht.1 ht.2 hi hj,(h.top z).off hz.1 hz.2 hi hj]

/-- There is one rectangle and two identical punctured planes.
Exactly one of the two empty lines at the rectangle opens completely. -/
theorem Book.rigid (h : Book F)
    (fx : ∀ i, F i y z=1) (fy : ∀ j, F x j z=1) (fz : ∀ k, F x y k=1)
    (ha : F a y c=0) (hb : F x b c=0) :
    area (pageZ F c)=4 ∧ area (pageZ F z)=8 ∧
    (∀ t, t≠c → pageZ F t=pageZ F z) ∧
    horiz (pageZ F z) a + vert (pageZ F z) b=5 := by
  obtain ⟨ra,rb,rm,ne,g⟩ := h.profile fx fy fz ha hb
  have eg := g z (Ne.symm ne)
  refine ⟨?_,eg.1,fun t ht => h.parallel ne ht eg (g t ht) ra rb,
    (h.top z).cross eg.1 eg.2⟩
  have he := (h.top c).valid a b
  have ht := (h.top c).even
  have hr : horiz (pageZ F c) a=0 := by simp [horiz,pageZ,sum3,ra]
  have hv : vert (pageZ F c) b=0 := by simp [vert,pageZ,sum3,rb]
  have hx : pageZ F c a b = 0 := ra _
  omega

end Ternary.Auk
