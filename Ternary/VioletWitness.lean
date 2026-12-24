import Ternary.VioletShort

/-! A sharp six-axis example made of three diagonal fibres and six punctured partitions. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

abbrev Triple := Letter × Letter × Letter

def perms : List Triple :=
  [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]

open Side in
def fibre (t : Letter) : List (Box 6) :=
  ([0,1,2].map fun c : Letter =>
    (one t,one t,omitOne c,one t,one t,one t,())) ++
  ((perms.filter fun p => p.2.2 != t).map fun (a,b,c) =>
    (omitOne a,omitOne b,one c,one t,one t,one t,())) ++
  (perms.map fun (a,b,c) =>
    (one t,one t,one t,omitOne a,omitOne b,omitOne c,()))

open Side in
def tail (p : Triple) : List (Box 6) :=
  let (a,b,c) := p
  let s := one c
  let d := omitOne c
  [(d,s,s),(s,d,s),(s,s,d),(d,d,s),(d,s,d),(s,d,d),(d,d,d)].map fun (i,j,k) =>
    (omitOne a,omitOne b,omitOne c,i,j,k,())

/-- Coordinates 3,4,5 simultaneously attain all nine minima. -/
def example81 : List (Box 6) :=
  [0,1,2].flatMap fibre ++ perms.flatMap tail

private theorem line00 : ∀ c i j k : Fin 3,
    tally example81 (0,0,c,i,j,k,()) = 2 := by decide +kernel

private theorem line01 : ∀ c i j k : Fin 3,
    tally example81 (0,1,c,i,j,k,()) = 2 := by decide +kernel

private theorem line02 : ∀ c i j k : Fin 3,
    tally example81 (0,2,c,i,j,k,()) = 2 := by decide +kernel

private theorem line10 : ∀ c i j k : Fin 3,
    tally example81 (1,0,c,i,j,k,()) = 2 := by decide +kernel

private theorem line11 : ∀ c i j k : Fin 3,
    tally example81 (1,1,c,i,j,k,()) = 2 := by decide +kernel

private theorem line12 : ∀ c i j k : Fin 3,
    tally example81 (1,2,c,i,j,k,()) = 2 := by decide +kernel

private theorem line20 : ∀ c i j k : Fin 3,
    tally example81 (2,0,c,i,j,k,()) = 2 := by decide +kernel

private theorem line21 : ∀ c i j k : Fin 3,
    tally example81 (2,1,c,i,j,k,()) = 2 := by decide +kernel

private theorem line22 : ∀ c i j k : Fin 3,
    tally example81 (2,2,c,i,j,k,()) = 2 := by decide +kernel

theorem example_exact : Double example81 := by
  rintro ⟨a,b,c,i,j,k,_⟩
  rcases three_letters a with rfl|rfl|rfl <;> rcases three_letters b with rfl|rfl|rfl
  · exact line00 c i j k
  · exact line01 c i j k
  · exact line02 c i j k
  · exact line10 c i j k
  · exact line11 c i j k
  · exact line12 c i j k
  · exact line20 c i j k
  · exact line21 c i j k
  · exact line22 c i j k

theorem example_full :
    example81.length=81 ∧ Full example81 3 ∧ Full example81 4 ∧ Full example81 5 := by
  unfold Full Minimum
  decide +kernel

theorem example_ranks :
    C example81 0=0 ∧ C example81 1=9 ∧ C example81 2=12 ∧ C example81 3=18 ∧
    C example81 4=18 ∧ C example81 5=18 ∧ C example81 6=6 := by
  decide +kernel

theorem double_full_exact :
    (∀ A : List (Box 6), Double A → ∀ s t, s≠t → Full A s → Full A t → 81 ≤ A.length) ∧
    ∃ A : List (Box 6), Double A ∧ A.length=81 ∧ Full A 3 ∧ Full A 4 ∧ Full A 5 :=
  ⟨fun _ h _ _ ne x y => (two_full h x y ne).1,example81,example_exact,example_full⟩

end Ternary.Violet
