import Ternary.Basic

/-! Common notation for the optimal four-dimensional families. -/
namespace Ternary.Label

inductive S3 | abc | acb | bac | bca | cab | cba
  deriving DecidableEq, Repr

open S3

def act : S3 → Fin 3 → Fin 3
  | abc, x => if x = 0 then 0 else if x = 1 then 1 else 2
  | acb, x => if x = 0 then 0 else if x = 1 then 2 else 1
  | bac, x => if x = 0 then 1 else if x = 1 then 0 else 2
  | bca, x => if x = 0 then 1 else if x = 1 then 2 else 0
  | cab, x => if x = 0 then 2 else if x = 1 then 0 else 1
  | cba, x => if x = 0 then 2 else if x = 1 then 1 else 0

def comp : S3 → S3 → S3
  | abc, abc => abc
  | abc, acb => acb
  | abc, bac => bac
  | abc, bca => bca
  | abc, cab => cab
  | abc, cba => cba
  | acb, abc => acb
  | acb, acb => abc
  | acb, bac => cab
  | acb, bca => cba
  | acb, cab => bac
  | acb, cba => bca
  | bac, abc => bac
  | bac, acb => bca
  | bac, bac => abc
  | bac, bca => acb
  | bac, cab => cba
  | bac, cba => cab
  | bca, abc => bca
  | bca, acb => bac
  | bca, bac => cba
  | bca, bca => cab
  | bca, cab => abc
  | bca, cba => acb
  | cab, abc => cab
  | cab, acb => cba
  | cab, bac => acb
  | cab, bca => abc
  | cab, cab => bca
  | cab, cba => bac
  | cba, abc => cba
  | cba, acb => cab
  | cba, bac => bca
  | cba, bca => bac
  | cba, cab => acb
  | cba, cba => abc

def inv : S3 → S3
  | abc => abc
  | acb => acb
  | bac => bac
  | bca => cab
  | cab => bca
  | cba => cba

def perms : List S3 := [abc, acb, bac, bca, cab, cba]

def alph : List (Fin 3) := [0,1,2]

abbrev Colour := S3 → Fin 3

def Related (a b : Colour) : Prop :=
  ∃ u v w : S3, ∀ s, b (comp (comp u s) v) = act w (a s)

def diagonal (f g : Fin 3 → Fin 3) (i : Fin 3) : Point 3 := (i, f i, g i, ())

def permuted (f g : Fin 3 → Fin 3) (s : S3) : Point 3 :=
  (act s 0, f (act s 1), g (act s 2), ())

def thin : Fin 3 × Point 3 → Box 4
  | (v,x,y,z,()) => (.omitOne v, .one x, .one y, .one z, ())

def thick : Fin 3 × Point 3 → Box 4
  | (v,x,y,z,()) => (.one v, .omitOne x, .omitOne y, .omitOne z, ())

def full : Fin 3 × Point 3 → Box 4
  | (v,x,y,z,()) => (.omitOne v, .omitOne x, .omitOne y, .omitOne z, ())

def diagonals (f g : Fin 3 → Fin 3) :=
  alph.flatMap fun i => alph.map fun v => (v, diagonal f g i)

def labels (f g : Fin 3 → Fin 3) (c : Colour) :=
  perms.map fun s => (c s, permuted f g s)

def family (f g : Fin 3 → Fin 3) (c : Colour) :=
  (diagonals f g).map thin ++ ((labels f g c).map thick ++ (labels f g c).map full)

end Ternary.Label
