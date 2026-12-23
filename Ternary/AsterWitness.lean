import Ternary.AsterTrim

/-! Actual lists of twenty-two occurrences. Pad to four decimal
digits: 0--2 select one letter, 3--5 omit one letter. -/
namespace Ternary.Aster
open Lower Chart Joint Support Wren Xylem
set_option maxHeartbeats 3800000
set_option maxRecDepth 4096

private def side (v : Nat) : Side :=
  if h : v < 3 then .one ⟨v,h⟩ else .omitOne ⟨v%3,by omega⟩

private def box (u : Nat) : Box 4 :=
  (side (u/1000),side (u/100%10),side (u/10%10),side (u%10),())

def covered (L : List (Box 4)) : Bool :=
  decide (L.length = 22 ∧ ∀ i j k l : Fin 3, tally L (i,j,k,l,()) = 2)

private def w0 : List (Box 4) :=
  [2003,2004,2005,2340,2350,2430,2530,3033,3323,3353,4033,
   4323,4353,5114,5115,5223,5340,5430,5452,5455,5542,5545].map box

private theorem h0 : table w0 = form 0 0 0 0 3 0 0 3 4 0 0 0 2 2 4 4 ∧ covered w0 = true := by
  decide +kernel

private def w1 : List (Box 4) :=
  [2223,2224,2225,2352,2452,2532,2542,3255,3525,3555,4255,
   4525,4555,5223,5224,5225,5253,5254,5523,5524,5553,5554].map box

private theorem h1 : table w1 = form 0 0 0 0 3 0 0 3 4 0 0 0 4 4 0 4 ∧ covered w1 = true := by
  decide +kernel

private def w2 : List (Box 4) :=
  [2223,2224,2225,2352,2355,2452,2455,2532,2535,2542,2545,
   5223,5224,5225,5352,5355,5452,5455,5532,5535,5542,5545].map box

private theorem h2 : table w2 = form 0 0 0 0 3 0 0 3 4 0 0 4 0 0 4 4 ∧ covered w2 = true := by
  decide +kernel

private def w3 : List (Box 4) :=
  [2203,2204,2205,2330,2430,2540,2550,3233,3523,3553,4233,
   4523,4553,5132,5241,5251,5304,5330,5424,5454,5525,5555].map box

private theorem h3 : table w3 = form 0 0 0 0 3 0 3 0 4 0 0 0 2 5 1 4 ∧ covered w3 = true := by
  decide +kernel

private def w4 : List (Box 4) :=
  [2203,2204,2205,2332,2432,2542,2552,3235,3525,3555,4235,
   4525,4555,5133,5232,5240,5250,5303,5423,5453,5524,5554].map box

private theorem h4 : table w4 = form 0 0 0 0 3 0 3 0 4 0 0 0 3 5 0 4 ∧ covered w4 = true := by
  decide +kernel

private def w5 : List (Box 4) :=
  [2223,2224,2225,2352,2452,2532,2542,3255,3525,3555,4255,
   4525,4555,5232,5235,5242,5245,5252,5523,5524,5553,5554].map box

private theorem h5 : table w5 = form 0 0 0 0 3 0 3 0 4 0 0 0 4 4 0 4 ∧ covered w5 = true := by
  decide +kernel

private def w6 : List (Box 4) :=
  [1435,2103,2104,2105,2332,2335,2442,2452,2532,2535,3405,
   4425,4455,5232,5242,5252,5325,5355,5523,5524,5553,5554].map box

private theorem h6 : table w6 = form 0 0 0 0 3 0 3 0 4 0 0 3 0 5 0 4 ∧ covered w6 = true := by
  decide +kernel

private def w7 : List (Box 4) :=
  [223,224,225,352,452,532,535,542,545,2355,2455,
   3232,3242,3252,3325,3425,3523,3524,3553,3554,5355,5455].map box

private theorem h7 : table w7 = form 0 0 0 0 3 0 3 0 4 0 0 4 0 4 0 4 ∧ covered w7 = true := by
  decide +kernel

private def w8 : List (Box 4) :=
  [1253,1254,1255,2223,2224,2225,2523,2524,2525,3552,3555,
   4352,4355,4452,4455,5223,5224,5225,5532,5535,5542,5545].map box

private theorem h8 : table w8 = form 0 0 0 0 3 0 0 3 0 3 3 0 0 0 5 5 ∧ covered w8 = true := by
  decide +kernel

private def w9 : List (Box 4) :=
  [2223,2224,2225,2253,2254,2255,2531,2541,2551,3524,3554,
   4524,4554,5232,5242,5252,5325,5355,5425,5455,5523,5553].map box

private theorem h9 : table w9 = form 0 0 0 0 3 0 3 0 3 0 3 0 0 5 0 5 ∧ covered w9 = true := by
  decide +kernel

private def w10 : List (Box 4) :=
  [2204,2205,2223,2233,2253,2330,2430,2540,2550,3523,3553,
   4523,4553,5232,5242,5252,5325,5355,5425,5455,5524,5554].map box

private theorem h10 : table w10 = form 0 0 0 0 3 0 3 0 4 0 2 0 0 5 0 5 ∧ covered w10 = true := by
  decide +kernel

private def w11 : List (Box 4) :=
  [203,204,205,332,335,432,435,540,550,1513,2523,
   3232,3242,3252,3325,3355,3425,3455,3524,3554,4553,5543].map box

private theorem h11 : table w11 = form 0 0 0 0 3 0 3 0 4 2 0 2 0 3 0 5 ∧ covered w11 = true := by
  decide +kernel

private def w12 : List (Box 4) :=
  [2203,2204,2205,2332,2432,2542,2552,3235,3525,3555,4235,
   4525,4555,5013,5123,5232,5240,5250,5353,5443,5524,5554].map box

private theorem h12 : table w12 = form 0 0 0 0 3 0 3 2 4 0 0 0 2 3 0 5 ∧ covered w12 = true := by
  decide +kernel

private def w13 : List (Box 4) :=
  [2203,2204,2205,2232,2232,2535,2545,2553,2554,3235,3522,
   4235,4522,5245,5253,5254,5322,5422,5535,5545,5553,5554].map box

private theorem h13 : table w13 = form 0 0 0 2 3 4 0 0 0 0 0 4 5 0 0 4 ∧ covered w13 = true := by
  decide +kernel

private def w14 : List (Box 4) :=
  [35,1135,2203,2204,2205,2232,2232,2545,2553,2554,3435,
   3522,4335,4522,5245,5253,5254,5322,5422,5545,5553,5554].map box

private theorem h14 : table w14 = form 0 0 0 2 3 4 0 0 0 0 2 3 3 0 0 5 ∧ covered w14 = true := by
  decide +kernel

private def w15 : List (Box 4) :=
  [4,5,1113,1114,1115,1403,2224,2225,2243,3413,3450,
   3540,3543,4003,4350,4353,4530,4533,5340,5343,5430,5433].map box

private theorem h15 : table w15 = form 0 0 0 0 7 0 0 1 0 1 1 0 0 1 6 5 ∧ covered w15 = true := by
  decide +kernel

private def w16 : List (Box 4) :=
  [3,4,5,1113,1114,1115,2223,2224,2225,3450,3453,
   3540,3543,4350,4353,4530,4533,5340,5343,5430,5431,5432].map box

private theorem h16 : table w16 = form 0 0 0 0 9 0 0 0 0 0 0 0 0 0 8 5 ∧ covered w16 = true := by
  decide +kernel

private def w17 : List (Box 4) :=
  [3,4,5,1113,1114,1115,2223,2224,2225,3450,3453,
   3540,3543,4350,4353,4530,4533,5340,5343,5413,5423,5430].map box

private theorem h17 : table w17 = form 0 0 0 0 9 0 0 0 0 0 0 0 0 2 6 5 ∧ covered w17 = true := by
  decide +kernel

private def w18 : List (Box 4) :=
  [3,4,5,430,1113,1114,1115,1430,2223,2224,2225,
   3450,3453,3540,3543,4350,4353,4530,4533,5340,5343,5433].map box

private theorem h18 : table w18 = form 0 0 0 0 9 0 0 0 2 0 0 0 0 0 5 6 ∧ covered w18 = true := by
  decide +kernel

private def w19 : List (Box 4) :=
  [2222,2222,2352,2452,2532,2542,3225,3255,3525,3555,4225,
   4255,4525,4555,5223,5224,5253,5254,5523,5524,5553,5554].map box

private theorem h19 : table w19 = form 2 0 0 0 0 0 0 4 4 0 0 0 4 4 0 4 ∧ covered w19 = true := by
  decide +kernel

private def w20 : List (Box 4) :=
  [350,530,1451,1541,2222,2222,2345,2435,3115,3254,3524,
   3554,4005,4253,4523,4553,5004,5113,5342,5345,5432,5435].map box

private theorem h20 : table w20 = form 2 0 0 0 0 0 0 4 4 0 0 2 2 2 2 4 ∧ covered w20 = true := by
  decide +kernel

private def w21 : List (Box 4) :=
  [2222,2222,2235,2245,2253,2254,2513,2514,2515,3542,3545,
   4542,4545,5223,5224,5225,5352,5355,5452,5455,5532,5535].map box

private theorem h21 : table w21 = form 2 0 0 0 0 0 0 3 0 3 4 0 0 0 5 5 ∧ covered w21 = true := by
  decide +kernel

private def w22 : List (Box 4) :=
  [3,4,5,1113,1114,1115,2220,2221,2223,2224,3450,
   3453,3540,3543,4350,4353,4530,4533,5340,5343,5430,5433].map box

private theorem h22 : table w22 = form 2 0 0 0 8 0 0 0 0 0 0 0 0 0 6 6 ∧ covered w22 = true := by
  decide +kernel

def examples := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,w18,w19,w20,w21,w22]

private theorem combine {A : List (Box 4)} {x : P4}
    {B : List (List (Box 4))} {xs : List P4}
    (h : table A = x ∧ covered A = true)
    (t : B.map table = xs ∧ B.all covered = true) :
    (A::B).map table = x::xs ∧ (A::B).all covered = true := by
  exact ⟨by rw [List.map_cons,h.1,t.1],by rw [List.all_cons,h.2,t.2]; rfl⟩

theorem checked : examples.map table = catalogue ∧ examples.all covered = true := by
  unfold examples catalogue
  apply combine h0
  apply combine h1
  apply combine h2
  apply combine h3
  apply combine h4
  apply combine h5
  apply combine h6
  apply combine h7
  apply combine h8
  apply combine h9
  apply combine h10
  apply combine h11
  apply combine h12
  apply combine h13
  apply combine h14
  apply combine h15
  apply combine h16
  apply combine h17
  apply combine h18
  apply combine h19
  apply combine h20
  apply combine h21
  apply combine h22
  exact ⟨rfl,rfl⟩

theorem witnessed {x : P4} (m : x ∈ catalogue) : Occurs x := by
  rw [← checked.1] at m
  obtain ⟨L,hl,eq⟩ := List.mem_map.mp m
  have h := of_decide_eq_true (List.all_eq_true.mp checked.2 L hl)
  exact ⟨L,fun v => h.2 v.1 v.2.1 v.2.2.1 v.2.2.2.1,h.1,eq⟩

end Ternary.Aster
