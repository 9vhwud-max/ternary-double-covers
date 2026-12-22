import Ternary.DawnBins

/-! Prefix marks at one tail window. The weights in this file are
integers before reduction modulo two. -/
namespace Ternary.EmberPattern
open Lower Chart DawnMix
set_option maxHeartbeats 1500000
abbrev I := Fin 3
abbrev Array3 := I → I → I → Nat
def cube (f : Array3) := tri fun i => tri fun j => tri (f i j)
def plane (f : Array3) (j : I) := tri fun k => tri fun i => f i j k
def flip (f : Array3) : Array3 := fun j i k => f i j k

theorem planes (f : Array3) : tri (plane f) = cube f := by
  simp only [cube,plane,tri]
  omega

theorem flipped (f : Array3) : cube (flip f) = cube f := by
  simp only [cube,flip,tri]
  omega

variable {α : Type} (L : List α) (u v w : α → Side) (m : α → Nat)

def wide (u : α → Side) := ∀ b ∈ L, size (u b) = 2
def arr : Array3 := fun i j k =>
  total L (fun b => (u b).hit i * (v b).hit j * (w b).hit k * m b)
def marked := total L (fun b => m b % 2)
def layer (i : I) := total L (fun b => om (u b) i * (m b % 2))
def flow (i j : I) := total L (fun b => om (u b) i * (v b).hit j * (m b % 2))
def stream : Array3 := fun i j k =>
  total L (fun b => om (u b) i * (v b).hit j * (w b).hit k * (m b % 2))

private theorem omHit (s : Side) (i : I) : s.hit i + om s i = 1 := by
  cases s with
  | one t | omitOne t => revert i t;decide

private theorem omSize (s : Side) : size s = 2 → tri (om s) = 1 := by
  cases s with
  | one t | omitOne t => revert t;decide

private theorem lin (h : wide L u) (j k : I) :
    tri (fun i => arr L u v w m i j k) =
      2*total L (fun b => (v b).hit j * (w b).hit k * m b) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have a := ih (fun c n => h c (List.mem_cons_of_mem b n))
    have e := congrArg (· * (v b).hit j * (w b).hit k * m b) (h b List.mem_cons_self)
    simp only [tri,arr,total_cons,size] at *
    grind

theorem evenLine (h : wide L u) (j k : I) :
    tri (fun i => arr L u v w m i j k) % 2 = 0 := by
  rw [lin L u v w m h];omega

theorem evenPlane (h : wide L u) (q : wide L w) (j : I) :
    plane (arr L u v w m) j % 4 = 0 := by
  unfold plane
  simp only [lin L u v w m h]
  have a : tri (fun k => 2*total L (fun b => (v b).hit j*(w b).hit k*m b)) =
      4*total L (fun b => (v b).hit j*m b) := by
    clear h
    induction L with
    | nil => rfl
    | cons b L ih =>
      have s := ih (fun c n => q c (List.mem_cons_of_mem b n))
      have e := congrArg (fun z => (v b).hit j*z*m b) (q b List.mem_cons_self)
      simp only [size,tri,total_cons] at *
      grind
  rw [a];omega

theorem streamMod (h : wide L u) (i j k : I) :
    tri (fun z => arr L u v w m z j k) % 4 =
      (2*arr L u v w m i j k + 2*stream L u v w m i j k)%4 := by
  rw [lin L u v w m h]
  clear h
  induction L with
  | nil => rfl
  | cons b L ih =>
    have e := congrArg (· * (v b).hit j * (w b).hit k * m b) (omHit (u b) i)
    have a := congrArg (fun z => om (u b) i * (v b).hit j * (w b).hit k * z)
      (show m b = m b%2 + 2*(m b/2) by omega)
    have f :
        (v b).hit j*(w b).hit k*m b =
        (u b).hit i*(v b).hit j*(w b).hit k*m b +
        om (u b) i*(v b).hit j*(w b).hit k*(m b%2) +
        2*(om (u b) i*(v b).hit j*(w b).hit k*(m b/2)) := by grind
    simp only [stream,arr,total_cons] at *
    omega

theorem flows (q : wide L w) (i j : I) :
    tri (stream L u v w m i j) = 2*flow L u v m i j := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have a := ih (fun c n => q c (List.mem_cons_of_mem b n))
    have e := congrArg (fun z => om (u b) i*(v b).hit j*z*(m b%2)) (q b List.mem_cons_self)
    simp only [size,tri,stream,flow,total_cons] at *
    grind

theorem layers (p : wide L v) (i : I) :
    tri (flow L u v m i) = 2*layer L u m i := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have a := ih (fun c n => p c (List.mem_cons_of_mem b n))
    have e := congrArg (fun z => om (u b) i*z*(m b%2)) (p b List.mem_cons_self)
    simp only [size,tri,flow,layer,total_cons] at *
    grind

theorem totalLayer (h : wide L u) :
    tri (layer L u m) = marked L m := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have a := ih (fun c n => h c (List.mem_cons_of_mem b n))
    have e := congrArg (· * (m b%2)) (omSize _ (h b List.mem_cons_self))
    simp only [tri,layer,marked,total_cons] at *
    grind

theorem byCol (h : wide L u) (j : I) :
    tri (fun i => flow L u v m i j) + layer L v m j = marked L m := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have a := ih (fun c n => h c (List.mem_cons_of_mem b n))
    have e := congrArg (· * (v b).hit j * (m b%2)) (omSize _ (h b List.mem_cons_self))
    have f := congrArg (· * (m b%2)) (omHit (v b) j)
    simp only [tri,layer,flow,marked,total_cons] at *
    grind

end Ternary.EmberPattern
