import Ternary.FlycatcherSharp

/-! Coordinate changes that transport hits, marks and templates. -/
namespace Ternary.Goldcrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

/-- A common change of coordinates for occurrences, test points,
windows and templates. The maps on the two test spaces pull back. -/
structure Motion (j : Nat) where
  box : Box j → Box j
  tag : Sheet j → Sheet j
  pt : Point j → Point j
  wd : Window j → Window j
  one : ∀ b x, hit (box b) x = hit b (pt x)
  area : ∀ b w, vol w (box b) = vol (wd w) b
  fits : ∀ e b, Matches e b → Matches (tag e) (box b)

def still (j : Nat) : Motion j where
  box := id
  tag := id
  pt := id
  wd := id
  one := fun _ _ => rfl
  area := fun _ _ => rfl
  fits := fun _ _ h => h

def thenDo (r s : Motion j) : Motion j where
  box b := s.box (r.box b)
  tag e := s.tag (r.tag e)
  pt x := r.pt (s.pt x)
  wd w := r.wd (s.wd w)
  one := fun _ _ => (s.one _ _).trans (r.one _ _)
  area := fun _ _ => (s.area _ _).trans (r.area _ _)
  fits := fun _ _ h => s.fits _ _ (r.fits _ _ h)

def behind (r : Motion j) : Motion (j+1) where
  box b := (b.1,r.box b.2)
  tag e := (e.1,r.tag e.2)
  pt x := (x.1,r.pt x.2)
  wd w := (w.1,r.wd w.2)
  one b x := congrArg (b.1.hit x.1 * ·) (r.one b.2 x.2)
  area b w := congrArg (overlap w.1 b.1 * ·) (r.area b.2 w.2)
  fits _ _ h := ⟨h.1,r.fits _ _ h.2⟩

def exchange (j : Nat) : Motion (j+2) where
  box b := (b.2.1,b.1,b.2.2)
  tag e := (e.2.1,e.1,e.2.2)
  pt x := (x.2.1,x.1,x.2.2)
  wd w := (w.2.1,w.1,w.2.2)
  one b x := by
    change b.2.1.hit x.1 * (b.1.hit x.2.1 * hit b.2.2 x.2.2) =
      b.1.hit x.2.1 * (b.2.1.hit x.1 * hit b.2.2 x.2.2)
    ac_rfl
  area b w := by
    change overlap w.1 b.2.1 * (overlap w.2.1 b.1 * vol w.2.2 b.2.2) =
      overlap w.2.1 b.1 * (overlap w.1 b.2.1 * vol w.2.2 b.2.2)
    ac_rfl
  fits _ _ h := ⟨h.2.1,h.1,h.2.2⟩

def last : (j : Nat) → Motion (j+1)
  | 0 => still 1
  | j+1 => thenDo (exchange j) (behind (last j))

end Ternary.Goldcrest
