import Ternary.Superpose
import Ternary.TowerBase

/-! Exact finite witnesses for the compatible-profile relaxation.
Each row k contains h(k,t) for t = 0,...,d-k. The top diagonal
is D * 2^k * X_k / choose(d,k). Lower diagonals are filled by
h(k,t) = (h(k,t+1)+h(k+1,t))/3. The kernel checks all identities
and inequalities, without invoking the generator. -/
namespace Ternary.Chart.Relax

def Profile (d m : Nat) : Prop :=
  ∃ (D : Nat) (h : Nat → Nat → Nat), 0 < D ∧ h 0 0 = 2*D ∧
    (∀ k t, k+t < d → h k (t+1)+h (k+1) t = 3*h k t) ∧
    (∀ n, n ≤ d → 2^n*D*floorSize n ≤ mass n h) ∧
    2^4*D*606 ≤ evalPrice h 4 (fun k => [59,52,38,23,0][k]?.getD 0) ∧
    2^6*D*167 ≤ evalPrice h 6 (fun k => [5,5,4,3,2,1,0][k]?.getD 0) ∧
    (∀ n, n ≤ d → ∀ i : Fin (n+1), Paid h D n (pulse i.val)) ∧
    mass d h = 2^d*D*m

private theorem of_finite {d m : Nat} (D : Nat) (h : Nat → Nat → Nat)
    (pos : 0 < D) (base : h 0 0 = 2*D)
    (adj : ∀ k t : Fin d, k.val+t.val < d →
      h k.val (t.val+1)+h (k.val+1) t.val = 3*h k.val t.val)
    (size : ∀ n : Fin (d+1), 2^n.val*D*floorSize n.val ≤ mass n.val h)
    (four : 2^4*D*606 ≤ evalPrice h 4 (fun k => [59,52,38,23,0][k]?.getD 0))
    (six : 2^6*D*167 ≤ evalPrice h 6 (fun k => [5,5,4,3,2,1,0][k]?.getD 0))
    (layers : ∀ n : Fin (d+1), ∀ i : Fin (n.val+1), Paid h D n.val (pulse i.val))
    (top : mass d h = 2^d*D*m) : Profile d m :=
  ⟨D,h,pos,base,fun k t he => adj ⟨k,by omega⟩ ⟨t,by omega⟩ he,
    fun n hn => size ⟨n,by omega⟩,four,six,
    fun n hn => layers ⟨n,by omega⟩,top⟩

-- The type counts at rank 9 are (0,11,0,46,100,82,103,74,73,0).
private def D9 := 2520*3^9

private def h9 (k t : Nat) : Nat :=
  let rows : List (List Nat) :=
    [[99202320,65761920,42290640,33760800,28648080,24494400,21520080,26943840,40415760,0],
     [231845040,154995120,93111120,72634320,61449840,51963120,37616400,40415760,121247280],
     [540540000,371874240,206699040,156453120,132386400,118272960,72433440,0],
     [1249745760,908923680,463644000,336972960,278886240,282385440,217300320],
     [2840313600,2263127040,1053959040,732032640,554273280,629856000],
     [6257813760,5735422080,2429844480,1641824640,1032963840],
     [13038019200,14776421760,5647708800,3892510080],
     [24337635840,38681556480,13050616320],
     [34331351040,102994053120],
     [0]]
  ((rows[k]?.getD [])[t]?).getD 0

set_option maxHeartbeats 6000000 in
private theorem paid9 : ∀ n : Fin 10, ∀ i : Fin (n.val+1),
    Paid h9 D9 n.val (pulse i.val) := by
  decide +kernel

theorem profile9 : Profile 9 489 :=
  of_finite D9 h9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) paid9 (by decide +kernel)

-- The type counts at rank 10 are (0,21,0,1,258,0,326,69,153,88,0).
private def D10 := 2520*3^10

private def h10 (k t : Nat) : Nat :=
  let rows : List (List Nat) :=
    [[297606960,195460776,128241792,101297952,85882032,73454040,67464576,69809040,138883248,208324872,0],
     [697360104,458140536,283427424,218011824,184192056,152897544,132584688,70543872,208324872,624974616],
     [1633939776,1090994184,632270448,469843416,399678624,326107944,327210192,3306744,0],
     [3810825144,2640712104,1426967928,1009851624,872927928,651113640,978323832,9920232],
     [8791763328,6495168384,3271052160,2156626944,1967670144,975017088,2925051264],
     [19880121600,16214452992,7656529536,4502210688,4927993344,0],
     [43425911808,40986829440,18467377920,8578638720,14783980032],
     [89290905984,104493110400,46823495040,10951936128],
     [163379607552,266655836160,129518548992],
     [223482986496,670448959488],
     [0]]
  ((rows[k]?.getD [])[t]?).getD 0

set_option maxHeartbeats 6000000 in
private theorem paid10 : ∀ n : Fin 11, ∀ i : Fin (n.val+1),
    Paid h10 D10 n.val (pulse i.val) := by
  decide +kernel

theorem profile10 : Profile 10 916 :=
  of_finite D10 h10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) paid10 (by decide +kernel)

-- The type counts at rank 11 are (0,19,2,1,338,65,472,283,233,191,120,0).
private def D11 := 27720*3^11

private def h11 (k t : Nat) : Nat :=
  let rows : List (List Nat) :=
    [[9821029680,6382121760,4278128400,3371082624,2839254768,2439059040,2135036880,1895866560,1973023920,3849050016,5654532240,0],
     [23080967280,14868236880,9463302576,7273993104,6078705264,5182140240,4509244080,3714575760,2070021744,5892617808,16963596720],
     [54374664960,35141408064,21115914624,15743274048,13053975552,11037176640,9813156480,9073705536,317447424,714256704],
     [127982586816,84308309568,47604469824,34175846592,28124750016,23298373440,20365763904,26903669184,238085568],
     [299639450880,205320458880,108637562880,74402789760,61075876608,49529356416,34193622528,80472921984],
     [693597893760,507323813760,251509898880,162132492672,133698273408,114394446720,22107945600],
     [1573469867520,1270461542400,592397203968,352699204608,286700373504,321075394560],
     [3449948060160,3218987423232,1424492407296,771397240320,539025725952],
     [7130856757248,8232469862400,3502079981568,1775165995008],
     [13160100409344,21195329605632,8731073949696],
     [18284971622400,54854914867200],
     [0]]
  ((rows[k]?.getD [])[t]?).getD 0

set_option maxHeartbeats 12000000 in
private theorem paid11 : ∀ n : Fin 12, ∀ i : Fin (n.val+1),
    Paid h11 D11 n.val (pulse i.val) := by
  decide +kernel

theorem profile11 : Profile 11 1724 :=
  of_finite D11 h11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) paid11 (by decide +kernel)

end Ternary.Chart.Relax
