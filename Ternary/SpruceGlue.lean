import Ternary.SpruceTen

/-! Two light rows cover nine entries. The weight gives the last one. -/
namespace Ternary.Spruce
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


def coverPairs (v : List Six) (ok : Six → Six → Bool) (build : Six → Six → Ten) :=
  sides.all fun a => v.all fun b => !ok a b || acceptable (build a b)

theorem coverPairs_use {v : List Six} {ok : Six → Six → Bool} {build : Six → Six → Ten}
    (check : coverPairs v ok build = true) {a b : Six} {x : Ten}
    (ha : a ∈ sides) (hb : b ∈ v) (recov : ok a b=true ∧ build a b=x) :
    acceptable x = true := by
  simp only [coverPairs,List.all_eq_true] at check
  have u := check a ha b hb
  simpa [recov.1,recov.2] using u

def p01 (a b : Six) : Ten :=
  let z := 14-(a.p+a.q+a.r+a.s+a.t+a.u+b.s+b.t+b.u)
  ⟨z,b.s,b.t,b.u,a.s,a.t,a.u,a.p,a.q,a.r⟩

def p01ok (a b : Six) :=
  a.p == b.p && a.q == b.q && a.r == b.r

theorem p01_rec (x : Ten) (h : mass x=14) :
    p01ok (row0 x) (row1 x)=true ∧ p01 (row0 x) (row1 x)=x := by
  refine ⟨by simp [p01ok,row0,row1],?_⟩
  cases x
  simp [mass,p01,row0,row1] at h ⊢
  omega

def p02 (a b : Six) : Ten :=
  let z := 14-(a.p+a.q+a.r+a.s+a.t+a.u+b.p+b.q+b.s)
  ⟨b.p,z,b.s,b.q,a.s,a.t,a.u,a.p,a.q,a.r⟩

def p02ok (a b : Six) :=
  a.r == b.u && a.t == b.t && a.u == b.r

theorem p02_rec (x : Ten) (h : mass x=14) :
    p02ok (row0 x) (row2 x)=true ∧ p02 (row0 x) (row2 x)=x := by
  refine ⟨by simp [p02ok,row0,row2],?_⟩
  cases x
  simp [mass,p02,row0,row2] at h ⊢
  omega

def p03 (a b : Six) : Ten :=
  let z := 14-(a.p+a.q+a.r+a.s+a.t+a.u+b.p+b.q+b.s)
  ⟨b.p,b.s,z,b.q,a.s,a.t,a.u,a.p,a.q,a.r⟩

def p03ok (a b : Six) :=
  a.q == b.u && a.s == b.t && a.u == b.r

theorem p03_rec (x : Ten) (h : mass x=14) :
    p03ok (row0 x) (row3 x)=true ∧ p03 (row0 x) (row3 x)=x := by
  refine ⟨by simp [p03ok,row0,row3],?_⟩
  cases x
  simp [mass,p03,row0,row3] at h ⊢
  omega

def p04 (a b : Six) : Ten :=
  let z := 14-(a.p+a.q+a.r+a.s+a.t+a.u+b.s+b.t+b.u)
  ⟨b.u,b.s,b.t,z,a.s,a.t,a.u,a.p,a.q,a.r⟩

def p04ok (a b : Six) :=
  a.p == b.p && a.s == b.q && a.t == b.r

theorem p04_rec (x : Ten) (h : mass x=14) :
    p04ok (row0 x) (row4 x)=true ∧ p04 (row0 x) (row4 x)=x := by
  refine ⟨by simp [p04ok,row0,row4],?_⟩
  cases x
  simp [mass,p04,row0,row4] at h ⊢
  omega

def p12 (a b : Six) : Ten :=
  let z := 14-(a.p+a.q+a.r+a.s+a.t+a.u+b.p+b.r+b.t)
  ⟨b.p,a.s,a.t,a.u,z,b.t,b.r,a.p,a.q,a.r⟩

def p12ok (a b : Six) :=
  a.r == b.u && a.t == b.s && a.u == b.q

theorem p12_rec (x : Ten) (h : mass x=14) :
    p12ok (row1 x) (row2 x)=true ∧ p12 (row1 x) (row2 x)=x := by
  refine ⟨by simp [p12ok,row1,row2],?_⟩
  cases x
  simp [mass,p12,row1,row2] at h ⊢
  omega

def p13 (a b : Six) : Ten :=
  let z := 14-(a.p+a.q+a.r+a.s+a.t+a.u+b.p+b.r+b.t)
  ⟨b.p,a.s,a.t,a.u,b.t,z,b.r,a.p,a.q,a.r⟩

def p13ok (a b : Six) :=
  a.q == b.u && a.s == b.s && a.u == b.q

theorem p13_rec (x : Ten) (h : mass x=14) :
    p13ok (row1 x) (row3 x)=true ∧ p13 (row1 x) (row3 x)=x := by
  refine ⟨by simp [p13ok,row1,row3],?_⟩
  cases x
  simp [mass,p13,row1,row3] at h ⊢
  omega

def p14 (a b : Six) : Ten :=
  let z := 14-(a.p+a.q+a.r+a.s+a.t+a.u+b.q+b.r+b.u)
  ⟨b.u,a.s,a.t,a.u,b.q,b.r,z,a.p,a.q,a.r⟩

def p14ok (a b : Six) :=
  a.p == b.p && a.s == b.s && a.t == b.t

theorem p14_rec (x : Ten) (h : mass x=14) :
    p14ok (row1 x) (row4 x)=true ∧ p14 (row1 x) (row4 x)=x := by
  refine ⟨by simp [p14ok,row1,row4],?_⟩
  cases x
  simp [mass,p14,row1,row4] at h ⊢
  omega

def p23 (a b : Six) : Ten :=
  let z := 14-(a.p+a.q+a.r+a.s+a.t+a.u+b.s+b.t+b.u)
  ⟨a.p,b.s,a.s,a.q,b.t,a.t,a.r,z,b.u,a.u⟩

def p23ok (a b : Six) :=
  a.p == b.p && a.q == b.q && a.r == b.r

theorem p23_rec (x : Ten) (h : mass x=14) :
    p23ok (row2 x) (row3 x)=true ∧ p23 (row2 x) (row3 x)=x := by
  refine ⟨by simp [p23ok,row2,row3],?_⟩
  cases x
  simp [mass,p23,row2,row3] at h ⊢
  omega

def p24 (a b : Six) : Ten :=
  let z := 14-(a.p+a.q+a.r+a.s+a.t+a.u+b.p+b.q+b.s)
  ⟨a.p,b.s,a.s,a.q,b.q,a.t,a.r,b.p,z,a.u⟩

def p24ok (a b : Six) :=
  a.p == b.u && a.s == b.t && a.t == b.r

theorem p24_rec (x : Ten) (h : mass x=14) :
    p24ok (row2 x) (row4 x)=true ∧ p24 (row2 x) (row4 x)=x := by
  refine ⟨by simp [p24ok,row2,row4],?_⟩
  cases x
  simp [mass,p24,row2,row4] at h ⊢
  omega

def p34 (a b : Six) : Ten :=
  let z := 14-(a.p+a.q+a.r+a.s+a.t+a.u+b.p+b.r+b.t)
  ⟨a.p,a.s,b.t,a.q,a.t,b.r,a.r,b.p,a.u,z⟩

def p34ok (a b : Six) :=
  a.p == b.u && a.s == b.s && a.t == b.q

theorem p34_rec (x : Ten) (h : mass x=14) :
    p34ok (row3 x) (row4 x)=true ∧ p34 (row3 x) (row4 x)=x := by
  refine ⟨by simp [p34ok,row3,row4],?_⟩
  cases x
  simp [mass,p34,row3,row4] at h ⊢
  omega

end Ternary.Spruce
