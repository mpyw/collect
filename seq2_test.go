package collect_test

import (
	"fmt"
	"strconv"
	"testing"

	"github.com/mpyw/collect"
)

func ExampleTryCollection_Seq2() {
	for n, err := range collect.Of("1", "x").Try().Map(strconv.Atoi).Seq2() {
		fmt.Println(n, err)
	}
	// Output:
	// 1 <nil>
	// 0 strconv.Atoi: parsing "x": invalid syntax
}

func TestSeq2OfZeroValue(t *testing.T) {
	assertResults(t, collect.TryCollection[int]{}.Seq2())
}
