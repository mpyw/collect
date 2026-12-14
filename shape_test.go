package collect_test

// shape and squareShape are the values the WhereInstanceOf example and test
// filter by type.
//
//declscope:shared // where_instance_of_test.go filters by it
type shape interface{ area() int }

//declscope:shared // where_instance_of_test.go filters by it
type squareShape int

func (s squareShape) area() int { return int(s * s) }
