import Model
set_option maxRecDepth 50000
set_option maxHeartbeats 0
namespace Coin
def M3r : Word := [false,false,true,true,false,false,false,false,false,false]
def M3cl : Word → Nat
  | false::true::true::false::false::false::false::false::false::_ => 9
  | true::true::false::false::false::false::false::false::_ => 8
  | true::false::false::false::false::false::false::_ => 7
  | false::false::false::false::false::false::_ => 6
  | false::false::false::false::false::_ => 5
  | false::false::false::false::_ => 4
  | false::false::false::_ => 3
  | false::false::_ => 2
  | false::_ => 1
  | _ => 0
def M3advance : Nat → Bool → Option Nat
  | 0,false => some 1
  | 0,true => some 0
  | 1,false => some 2
  | 1,true => some 0
  | 2,false => some 3
  | 2,true => some 0
  | 3,false => some 4
  | 3,true => some 0
  | 4,false => some 5
  | 4,true => some 0
  | 5,false => some 6
  | 5,true => some 0
  | 6,false => some 6
  | 6,true => some 7
  | 7,false => some 1
  | 7,true => some 8
  | 8,false => some 9
  | 8,true => some 0
  | 9,false => none
  | 9,true => some 0
  | _,_ => none
def M3 : Machine := ⟨M3r,10,M3cl,M3advance⟩
theorem M3_ok : verified M3 := by unfold verified; decide
#print axioms M3_ok
end Coin
