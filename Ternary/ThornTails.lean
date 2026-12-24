import Ternary.ThornJoin

/-! Check the three transverse cuts and their common set of eight totals. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

/-- Each residual direction picks the singleton masks on that direction
and the two-axis masks missing that direction, in each of the four columns. -/
def Col.projectA (c : Col) (p : Entry) : Col := ⟨c.z,c.o-p.1,p.2,0⟩
def Col.projectB (c : Col) (p : Entry) : Col := ⟨p.1,c.t-p.2,c.h,0⟩
def Col.peak (c : Col) : Col := ⟨c.z+c.o,c.o+c.t,c.t+c.h,0⟩
def Col.mid (c : Col) : Nat := c.o+256*c.t

def Mat.peak (f : Mat) : Mat := ⟨f.a.peak,f.b.peak,f.c.peak,f.d.peak⟩
def Mat.mid (f : Mat) : Nat :=
  f.a.mid+65536*f.b.mid+4294967296*f.c.mid+281474976710656*f.d.mid
def Mat.rSum (f : Mat) : Nat := 123+f.a.inc+f.b.inc+f.c.inc+f.d.inc

/-- w is the number paired in the residual direction. All four fields are additive. -/
structure View where
  w : Nat
  b : Nat
  v : Nat
  d : Nat
deriving Repr

def offset (x : Col) (p : Entry) : View :=
  let r := x.projectB p
  ⟨r.tot,r.id,((x.projectA p).plus r).id,p.1+256*p.2⟩

def joinView (u v : View) (k h : Nat) : View :=
  ⟨u.w + v.w,u.b+k*v.b,u.v+k*v.v,u.d+h*v.d⟩

def joinedView (u v : View) : View := joinView u v 4294967296 65536
def fullView (u v : View) : View := joinView u v 18446744073709551616 4294967296

def variants (x : Col) : List View :=
  (segment 0 x.o).flatMap fun i =>
    (segment 0 x.t).map fun j => offset x (i,j)

def duplex (x y : Col) : List View :=
  let a := variants x
  let b := variants y
  a.flatMap fun u => b.map (joinedView u)

def tails (f : Mat) (lo : Nat) : List Nat :=
  let shelf := rShelf.filter fun x => within x f.peak.id
  let c := duplex f.c f.d
  let hi := f.rSum-2*lo
  (duplex f.a f.b).flatMap fun l =>
    c.filterMap fun r =>
      let n := 41+l.w+r.w
      if decide (lo ≤ n) && decide (n ≤ hi) then
        let v := fullView l r
        if acceptsRow rGoal shelf v.v v.b n then some v.d else none
      else none

def leastWidth (f : Mat) :=
  if within rGoal f.peak.id then f.slot.base else 66

def Col.pool (x : Col) : Col :=
  ⟨3*x.z+2*x.o,2*x.o+4*x.t,x.t+6*x.h,0⟩

def Mat.pool (f : Mat) : Mat :=
  ⟨f.a.pool,f.b.pool,f.c.pool,f.d.pool⟩

def between (u : Nat) (xs : List Nat) (k : Nat) :=
  let a := (u/k)%256
  (xs.any fun x => decide (9*((x/k)%256) ≤ a)) &&
  (xs.any fun x => decide (a ≤ 9*((x/k)%256)))

def lanes : List Nat := [79228162514264337593543950336,281474976710656,4722366482869645213696,4294967296,1208925819614629174706176,20282409603651670423947251286016,1099511627776,1,65536,18446744073709551616,256,5192296858534827628530496329220096]

/-- At total width 198, if a 21 row is unavailable, the nine rows
have size 22. Each entry is bounded above and below by averaging. -/
def pooled (f : Mat) :=
  (f.rSum != 198) || within rGoal f.peak.id ||
    let s := rShelf.filter fun x => within x f.peak.id
    lanes.all (between f.pool.id s)

def Col.weight (x : Col) := x.z+2*x.o+4*x.t+8*x.h

/-- A word of four independent projected volumes; no uniqueness of its
decoding is needed. Each R cut has the same word. -/
def Mat.weight (f : Mat) :=
  f.a.weight+512*f.b.weight+262144*f.c.weight+134217728*f.d.weight

abbrev Tag := Nat × Nat × Nat

def tags : List Tag := [
  (0x40403000000030004000000040000,3624673296,0),
  (0x40404000200000002000000030300,3760197650,3),
  (0x40200000404000002030300000000,2690654720,0),
  (0x40403000400000000000300040000,3628074512,0),
  (0x40803000000030000000000040000,4698406928,0),
  (0x40004000400000004000000030300,2688557074,3),
  (0x40803000000000000000300040000,4697622032,0),
  (0x40003000400030004000000040000,2555125776,0),
  (0x40400000404000000030300000000,3227521536,0),
  (0x40003000400000004000300040000,2554340880,0),
  (0x40104000500000002030000000300,2958040070,3),
  (0x40303000500000000040000000300,3360690182,3),
  (0x40500000104000002000300030000,3492812300,0),
  (0x40700000103000000000300040000,4029154832,0),
  (0x40004000500000003030000000300,2689606662,3),
  (0x40800000003000000000300040000,4296541712,0),
  (0x40004000403000004000000000300,2690129926,3),
  (0x40004000400000004030000000300,2688560134,3),
  (0x40403000400000000040000000300,3628077062,3),
  (0x40304000500000000030000000300,3494906886,3),
  (0x40003000500000003040000000300,2555389958,3),
  (0x40500000003000003000300040000,3491241488,0),
  (0x40003000404000004000000000300,2556436486,3),
  (0x40404000400000000030000000300,3762293766,3),
  (0x40003000400000004040000000300,2554343430,3),
  (0x40400000003000004000300040000,3222808080,0),
  (0x50003000500000000060300000000,3092258304,0),
  (0x50003000500030000060000000000,3093043200,0),
  (0x50003000500000000060000000300,3092256774,3),
  (0x50004000500000000050000000300,3226473478,3),
  (0x50500000003000000020300040000,4028108304,0),
  (0x50003000204000003000000020300,3091208206,3),
  (0x50003000300000002040000020300,3090161678,3),
  (0x50300000003000002020300040000,3491241488,0),
  (0x50004000203000003000000020300,3224901646,3),
  (0x50004000300000002030000020300,3224378382,3),
  (0x50502000003000000000300040000,4296541712,0),
  (0x40004000400000005000000000500,2688559114,5),
  (0x40004000500000004000000000500,2689605642,5),
  (0x40900000000020000000300040000,4563928592,0),
  (0x50004000300000003000000020500,3224377362,5),
  (0x50602000000030000000200040000,4564190224,0),
  (0x50602000000020000000300040000,4563928592,0),
  (0x50001000600000001020700000000,2824871424,0),
  (0x50101000600000000020700000000,3093304832,0),
  (0x50000000800000000000900000000,2692747776,0),
  (0x50000000600000002000900000000,2690654720,0),
  (0x50200000600000000000900000000,3227521536,0),
  (0x60000000502000000000900000000,3227521536,0),
  (0x60000000500000000000900020000,3226472968,0),
  (0x40804000000000000000000040002,4831838226,0),
  (0x40004000400000004000000040002,2688557074,0),
  (0x40404000200000002000000040002,3760197650,0),
  (0x50004000500000000060000000002,3226474498,0),
  (0x50003000500000000070000000002,3092257794,0),
  (0x60000000600000000000800000002,3227521026,0)]

def sums (x : Nat) (a : List Tag) :=
  a.flatMap fun b => a.flatMap fun c =>
    let goal := x-b.2.1-c.2.1
    a.filterMap fun d =>
      if d.2.1 == goal then some (b.2.2+c.2.2+d.2.2) else none

def stencil (f : Mat) :=
  decide (201 ≤ f.rSum) || within rGoal f.peak.id ||
  let g := tags.filter fun t => within t.1 f.peak.id
  let w := sums f.weight g
  !w.isEmpty &&
    ((f.rSum != 198) ||
      ((w.any fun i => decide (3*i ≤ f.pool.a.o)) &&
       (w.any fun i => decide (f.pool.a.o ≤ 3*i))))

def enough (f : Mat) :=
  decide (198 ≤ f.rSum) ||
  decide (9*(198-f.rSum) ≤ (66-f.slot.base)*(3*f.b.z+f.b.o))

def compatible (f : Mat) : Bool :=
  let lo := leastWidth f
  decide (3*lo ≤ f.rSum) && enough f && pooled f && stencil f &&
  let z := tails f lo
  z.any fun p => z.any fun q => z.contains (f.mid-p-q)

/-- True denotes a forbidden survivor. -/
def bad (f : Mat) := decide (f ≠ wished) && compatible f

def counter (s : Slot) := (joined s).any bad

end Ternary.Thorn
